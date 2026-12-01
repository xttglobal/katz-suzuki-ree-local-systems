/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-! A nonzero squarefree element of a principal ideal domain has order one
at every prime containing it, stated as equality of localized ideals. -/
@[expose] public noncomputable section
namespace Ladic
variable {A : Type*} [CommRing A] [IsDedekindDomain A] [IsPrincipalIdealRing A]

theorem squarefree_localized_span_eq_maximal (x : A) (hx : Squarefree x) (hx0 : x ≠ 0)
    (p : Ideal A) [p.IsPrime] (hxp : x ∈ p) :
    Ideal.span {algebraMap A (Localization.AtPrime p) x} =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  let I : Ideal A := Ideal.span {x}
  have hI : I.IsRadical := isRadical_iff_span_singleton.mp hx.isRadical
  have hminimal : p ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxp)⟩, ?_⟩
    intro J hJ hJp
    have hJ0 : J ≠ ⊥ := by
      intro e
      have hxJ := hJ.2 (Ideal.subset_span (Set.mem_singleton x))
      rw [e, Submodule.mem_bot] at hxJ
      exact hx0 hxJ
    exact ((hJ.1.isMaximal hJ0).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hJp).symm.le
  calc
    Ideal.span {algebraMap A (Localization.AtPrime p) x} =
        I.map (algebraMap A (Localization.AtPrime p)) := by
      rw [Ideal.map_span, Set.image_singleton]
    _ = I.radical.map (algebraMap A (Localization.AtPrime p)) := by rw [hI.radical]
    _ = (I.map (algebraMap A (Localization.AtPrime p))).radical :=
      IsLocalization.map_radical p.primeCompl (Localization.AtPrime p) I
    _ = p.map (algebraMap A (Localization.AtPrime p)) :=
      IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime p) p I hminimal
    _ = IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
      Localization.AtPrime.map_eq_maximalIdeal

end Ladic
