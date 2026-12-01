/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LocalLocalizationAtPrime
public import Ladic.LocalizedIdealLengthBaseChange
public import Ladic.MonogenicLocalizedDifferent

/-! The quotient length at the contracted closed prime of a local
localization agrees with the length in that local ring. -/
@[expose] public noncomputable section
namespace Ladic
set_option backward.isDefEq.respectTransparency false

variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B'] [IsLocalRing B']
  (M : Submonoid B) [IsLocalization M B']

include M in
theorem localLocalization_idealQuotientLength (I : Ideal B) :
    localizedIdealQuotientLength I
      ((IsLocalRing.maximalIdeal B').comap (algebraMap B B')) =
        Module.length B' (B' ⧸ I.map (algebraMap B B')) := by
  let Q := (IsLocalRing.maximalIdeal B').comap (algebraMap B B')
  letI : IsLocalization Q.primeCompl B' := localLocalization_at_comap M
  let e := IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) B'
  have hi : (I.map (algebraMap B (Localization.AtPrime Q))).map e.toRingHom =
      I.map (algebraMap B B') := by
    rw [Ideal.map_map]
    congr 1
    ext b
    exact e.commutes b
  have hl := ringEquiv_ideal_quotient_length e.toRingEquiv
    (I.map (algebraMap B (Localization.AtPrime Q)))
  change Module.length B' (B' ⧸
    (I.map (algebraMap B (Localization.AtPrime Q))).map e.toRingHom) = _ at hl
  rw [hi] at hl
  exact hl.symm

variable {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]

include M in
theorem localLocalization_differentLength :
    localizedDifferentLength A B
      ((IsLocalRing.maximalIdeal B').comap (algebraMap B B')) =
        Module.length B' (B' ⧸ (differentIdeal A B).map (algebraMap B B')) :=
  localLocalization_idealQuotientLength M (differentIdeal A B)

end Ladic
