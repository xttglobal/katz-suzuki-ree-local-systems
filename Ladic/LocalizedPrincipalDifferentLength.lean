/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicLocalizedDifferent
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-! The length of a principal different power at a prime where its base
generator is a local uniformizer. -/
@[expose] public noncomputable section
namespace Ladic
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

theorem principalLocalizedDifferentLength (Q : Ideal B) [Q.IsPrime] (hQ : Q ≠ ⊥)
    (x : B) (m : ℕ) (hd : differentIdeal A B = Ideal.span {x ^ m})
    (hx : Ideal.span {algebraMap B (Localization.AtPrime Q) x} =
      IsLocalRing.maximalIdeal (Localization.AtPrime Q)) :
    localizedDifferentLength A B Q = m := by
  letI : IsDiscreteValuationRing (Localization.AtPrime Q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hQ _
  have hm : (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ m := by
    rw [hd, Ideal.map_span, Set.image_singleton, map_pow, ← Ideal.span_singleton_pow, hx]
  unfold localizedDifferentLength
  rw [hm]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal _ m

end Ladic
