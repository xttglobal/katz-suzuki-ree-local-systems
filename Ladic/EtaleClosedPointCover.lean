/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.Algebra.Ring.Fin

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

private def binaryEtaleFamily (A B : Type u) : Fin 2 → Type u :=
  Fin.cases A (fun _ => B)

private instance binaryEtaleFamily_commRing (A B : Type u) [CommRing A] [CommRing B] :
    ∀ i, CommRing (binaryEtaleFamily A B i) :=
  Fin.cases (inferInstanceAs (CommRing A)) (fun _ => inferInstanceAs (CommRing B))

private instance binaryEtaleFamily_algebra (R A B : Type u) [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] :
    ∀ i, Algebra R (binaryEtaleFamily A B i) :=
  Fin.cases (inferInstanceAs (Algebra R A)) (fun _ => inferInstanceAs (Algebra R B))

private instance binaryEtaleFamily_etale (R A B : Type u) [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra.Etale R A] [Algebra.Etale R B] :
    ∀ i, Algebra.Etale R (binaryEtaleFamily A B i) :=
  Fin.cases (inferInstanceAs (Algebra.Etale R A)) (fun _ => inferInstanceAs (Algebra.Etale R B))

/-- Binary products of étale algebras, via the finite product theorem. -/
theorem etale_prod (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B] :
    Algebra.Etale R (A × B) := by
  exact Algebra.Etale.of_equiv
    (AlgEquiv.ofRingEquiv (R := R) (f := RingEquiv.piFinTwo (binaryEtaleFamily A B))
      (fun _ => rfl))

/-- An étale neighborhood of a closed point becomes a faithfully flat
étale cover after adding a single principal open avoiding that point. -/
theorem etale_closedPoint_cover (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.Etale R A] (m : Ideal R) [hm : m.IsMaximal]
    (hpoint : (⟨m, inferInstance⟩ : PrimeSpectrum R) ∈
      Set.range (PrimeSpectrum.comap (algebraMap R A))) :
    ∃ s ∈ m, Algebra.Etale R (A × Localization.Away s) ∧
      Module.FaithfullyFlat R (A × Localization.Away s) := by
  classical
  have hopen : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R A))) := by
    simpa only [Set.image_univ] using
      (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := R) (S := A)) Set.univ isOpen_univ
  obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hopen _ hpoint
  obtain ⟨r, s, hs, hrs⟩ := hm.exists_inv hf
  haveI : Algebra.Etale R (A × Localization.Away s) := etale_prod R A _
  refine ⟨s, hs, inferInstance, Module.FaithfullyFlat.of_comap_surjective ?_⟩
  intro p
  by_cases hsf : f ∉ p.asIdeal
  · obtain ⟨q, hq⟩ := hsub hsf
    refine ⟨PrimeSpectrum.comap (RingHom.fst A (Localization.Away s)) q, ?_⟩
    change PrimeSpectrum.comap
      ((RingHom.fst A (Localization.Away s)).comp (algebraMap R (A × Localization.Away s))) q = p
    exact hq
  · have hss : s ∉ p.asIdeal := by
      intro hsm
      exact p.isPrime.one_notMem (hrs ▸ p.asIdeal.add_mem
        (p.asIdeal.mul_mem_left r (not_not.mp hsf)) hsm)
    have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away s))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
      exact hss
    obtain ⟨q, hq⟩ := hp
    refine ⟨PrimeSpectrum.comap (RingHom.snd A (Localization.Away s)) q, ?_⟩
    change PrimeSpectrum.comap
      ((RingHom.snd A (Localization.Away s)).comp (algebraMap R (A × Localization.Away s))) q = p
    exact hq

end Ladic
