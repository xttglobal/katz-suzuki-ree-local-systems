/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleClosedPointCover
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A jointly surjective affine etale family has a finite jointly surjective
subfamily indexed in the small universe, even when the original index is large. -/
theorem etaleFamily_finite_subcover (R : Type u) [CommRing R]
    {K : Type v} (B : K → Type u) [∀ k, CommRing (B k)]
    [∀ k, Algebra R (B k)] [∀ k, Algebra.Etale R (B k)]
    (hs : ∀ x : PrimeSpectrum R, ∃ k,
      x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B k)))) :
    ∃ (n : ℕ) (i : Fin n → K), ∀ x : PrimeSpectrum R, ∃ j,
      x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B (i j)))) := by
  classical
  let U (k : K) : Set (PrimeSpectrum R) :=
    Set.range (PrimeSpectrum.comap (algebraMap R (B k)))
  have ho (k : K) : IsOpen (U k) := by
    simpa only [Set.image_univ] using
      (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := R) (S := B k)) Set.univ isOpen_univ
  obtain ⟨s, hc⟩ := isCompact_univ.elim_finite_subcover U ho (by
    intro x _
    exact Set.mem_iUnion.mpr (hs x))
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, fun j => (e.symm j).val, ?_⟩
  intro x
  obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ x))
  refine ⟨e ⟨k, hk⟩, ?_⟩
  change x ∈ U ((e.symm (e ⟨k, hk⟩)).val)
  rw [e.symm_apply_apply]
  exact hx

/-- A finite jointly surjective etale family combines into a faithfully
flat etale product algebra, including the empty family. -/
theorem etaleFamily_pi_faithfullyFlat (R : Type u) [CommRing R]
    {K : Type v} [Finite K] (B : K → Type u) [∀ k, CommRing (B k)]
    [∀ k, Algebra R (B k)] [∀ k, Algebra.Etale R (B k)]
    (hs : ∀ x : PrimeSpectrum R, ∃ k,
      x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B k)))) :
    Module.FaithfullyFlat R (∀ k, B k) := by
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  obtain ⟨k, q, hq⟩ := hs p
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom B k) q, ?_⟩
  exact hq

end Ladic
