/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RankOneAbsoluteValue

/-! The conjugate absolute-value models map continuously and bijectively
onto the original valued field. Its original uniform structure is retained
by Mathlib's Valued.toNormedField. -/

@[expose] public noncomputable section
namespace Ladic
variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  [Valued E Γ] [Valuation.RankOne (Valued.v : Valuation E Γ)]

def conjugateRankOneToValued (σ : E ≃+* E) :
    WithAbs (conjugateRankOneAbsoluteValue (Valued.v : Valuation E Γ) σ) →+* E :=
  σ.toRingHom.comp (WithAbs.equiv
    (conjugateRankOneAbsoluteValue (Valued.v : Valuation E Γ) σ)).toRingHom

theorem conjugateRankOneToValued_continuous (σ : E ≃+* E) :
    Continuous (conjugateRankOneToValued (Γ := Γ) σ) := by
  letI : NormedField E := Valued.toNormedField E Γ
  exact (AddMonoidHomClass.isometry_of_norm (conjugateRankOneToValued (Γ := Γ) σ)
    (fun x => rfl)).continuous

theorem conjugateRankOneToValued_bijective (σ : E ≃+* E) :
    Function.Bijective (conjugateRankOneToValued (Γ := Γ) σ) :=
  σ.bijective.comp (WithAbs.equiv
    (conjugateRankOneAbsoluteValue (Valued.v : Valuation E Γ) σ)).bijective

end Ladic
