/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LocalizedIdealLengthBaseChange
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Localizing an affine ring and then at a prime preserves the ideal
quotient length at the contracted prime. -/
@[expose] public noncomputable section
namespace Ladic
variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
  (M : Submonoid B) [IsLocalization M C]

local instance localizedIdealLengthLocalization_algebra (Q : Ideal C) [Q.IsPrime] :
    Algebra B (Localization.AtPrime Q) :=
  OreLocalization.instAlgebra
local instance localizedIdealLengthLocalization_tower (Q : Ideal C) [Q.IsPrime] :
    IsScalarTower B C (Localization.AtPrime Q) := IsScalarTower.of_algebraMap_eq' rfl

include M in
theorem localizedIdealQuotientLength_localization (I : Ideal B)
    (Q : Ideal C) [Q.IsPrime] :
    localizedIdealQuotientLength I (Q.under B) =
      localizedIdealQuotientLength (I.map (algebraMap B C)) Q := by
  let P := Q.under B
  letI : IsLocalization.AtPrime (Localization.AtPrime Q) P :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime Q) Q
  let e := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
    (Localization.AtPrime Q)
  have he : e.toRingHom.comp (algebraMap B (Localization.AtPrime P)) =
      algebraMap B (Localization.AtPrime Q) := by
    ext b
    exact e.commutes b
  have hi : (I.map (algebraMap B (Localization.AtPrime P))).map e.toRingHom =
      (I.map (algebraMap B C)).map (algebraMap C (Localization.AtPrime Q)) := by
    rw [Ideal.map_map, he, Ideal.map_map, ← IsScalarTower.algebraMap_eq B C]
  have hl := ringEquiv_ideal_quotient_length e.toRingEquiv
    (I.map (algebraMap B (Localization.AtPrime P)))
  change Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸
        (I.map (algebraMap B (Localization.AtPrime P))).map e.toRingHom) = _ at hl
  rw [hi] at hl
  exact hl.symm

end Ladic
