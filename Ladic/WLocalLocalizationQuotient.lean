/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianCoverFactors
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Split affine open covers provide inverse representatives for denominators
outside a maximal ideal. -/
theorem splitOpenCovers_localization_inverse (R : Type u) [CommRing R]
    (hR : HasSplitOpenCovers (PrimeSpectrum R)) (m : Ideal R) [hm : m.IsMaximal]
    (s : R) (hs : s ∉ m) :
    ∃ b : R, algebraMap R (Localization.AtPrime m) s *
      algebraMap R (Localization.AtPrime m) b = 1 := by
  classical
  obtain ⟨r, t, ht, hrt⟩ := hm.exists_inv hs
  let U (i : ULift.{u} Bool) : Set (PrimeSpectrum R) :=
    cond i.down (PrimeSpectrum.basicOpen t) (PrimeSpectrum.basicOpen s)
  have hU (i) : IsOpen (U i) := by
    rcases i with ⟨b⟩
    cases b <;> exact (PrimeSpectrum.basicOpen _).isOpen
  have hc (p : PrimeSpectrum R) : ∃ i, p ∈ U i := by
    by_cases hp : s ∉ p.asIdeal
    · exact ⟨⟨false⟩, hp⟩
    · refine ⟨⟨true⟩, ?_⟩
      intro hpt
      exact p.isPrime.one_notMem (hrt ▸ p.asIdeal.add_mem
        (p.asIdeal.mul_mem_left r (not_not.mp hp)) hpt)
  obtain ⟨a, e, he, hsub⟩ := splitCover_idempotent_refinement R hR U hU hc
  have hex : ∃ i, e i ∉ m := by
    by_contra! hn
    have hsum := m.sum_mem (fun i (_ : i ∈ Finset.univ) => hn i)
    rw [he.complete] at hsum
    exact hm.isPrime.one_notMem hsum
  obtain ⟨i, hi⟩ := hex
  have hidx : i.1.down = false := by
    cases hb : i.1.down
    · rfl
    · have hp := hsub i (show (⟨m, inferInstance⟩ : PrimeSpectrum R) ∈
          PrimeSpectrum.basicOpen (e i) from hi)
      exact False.elim ((show t ∉ m from by simpa [U, hb] using hp) ht)
  have hle : (PrimeSpectrum.basicOpen (e i) : Set (PrimeSpectrum R)) ⊆
      PrimeSpectrum.basicOpen s := by simpa [U, hidx] using hsub i
  let J := Ideal.span {1 - e i}
  have hu : IsUnit (Ideal.Quotient.mk J s) :=
    isUnit_quotient_one_sub_of_basicOpen_le R (e i) s hle
  have hei : algebraMap R (Localization.AtPrime m) (e i) = 1 :=
    (IsIdempotentElem.iff_eq_one_of_isUnit
      (IsLocalization.map_units (Localization.AtPrime m) (⟨e i, hi⟩ : m.primeCompl))).mp
        ((he.idem i).map (algebraMap R (Localization.AtPrime m)))
  have hJ : J ≤ RingHom.ker (algebraMap R (Localization.AtPrime m)) := by
    rw [Ideal.span_le]
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    change algebraMap R (Localization.AtPrime m) (1 - e i) = 0
    rw [map_sub, map_one, hei, sub_self]
  let q : (R ⧸ J) →ₐ[R] Localization.AtPrime m :=
    Ideal.Quotient.liftₐ J (Algebra.ofId R (Localization.AtPrime m)) (fun x hx => hJ hx)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑hu.unit⁻¹ : R ⧸ J)
  refine ⟨b, ?_⟩
  have hv : Ideal.Quotient.mk J s * Ideal.Quotient.mk J b = 1 := by
    rw [hb]
    exact hu.mul_val_inv
  have hq (x : R) : q (Ideal.Quotient.mk J x) = algebraMap R (Localization.AtPrime m) x :=
    q.commutes x
  simpa only [map_mul, map_one, hq] using congrArg q hv

/-- In a ring with split open covers, every maximal localization is a quotient of the
ring. No closedness assumption on the maximal locus is needed. -/
theorem splitOpenCovers_localization_surjective (R : Type u) [CommRing R]
    (hR : HasSplitOpenCovers (PrimeSpectrum R)) (m : Ideal R) [m.IsMaximal] :
    Function.Surjective (algebraMap R (Localization.AtPrime m)) := by
  intro z
  obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj m.primeCompl z
  obtain ⟨b, hb⟩ := splitOpenCovers_localization_inverse R hR m s s.property
  refine ⟨r * b, ?_⟩
  rw [map_mul, ← hz, mul_assoc, hb, mul_one]

end Ladic
