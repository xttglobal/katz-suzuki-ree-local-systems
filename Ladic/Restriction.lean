/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralSheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

@[expose] public section

/-! # Restriction of coefficient sheaves

Restriction to an object of a site preserves small limits. In particular it
preserves finite free coefficient modules and their ranks. This constructs
constant integral lisse sheaves in every finite rank on the pro-étale site.
It does not assert that a covering direct image is lisse.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w w' z z'
namespace Ladic

section Slice
variable {C : Type w} [Category.{w'} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{v}) (U : C)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to a covering object preserves limits of small diagrams. -/
noncomputable instance restrictionPreservesLimitsOfShape
    (D : Type z) [Category.{z'} D] [Small.{v} D] :
    PreservesLimitsOfShape D (SheafOfModules.overFunctor.{v} R U) where
  preservesLimit {F} := {
    preserves := fun {c} hc => ⟨by
      apply isLimitOfReflects (SheafOfModules.forget (R.over U))
      apply PresheafOfModules.evaluationJointlyReflectsLimits
      intro V
      exact isLimitOfPreserves
        (SheafOfModules.evaluation R ((Over.forget U).op.obj V)) hc⟩ }

/-- Finite free coefficients restrict to finite free coefficients of the same rank. -/
noncomputable def finiteFreeRestrictionIso (r : ℕ) :
    (finiteFree R r).over U ≅ finiteFree (R.over U) r :=
  PreservesProduct.iso (SheafOfModules.overFunctor R U) (fun _ : Fin r => SheafOfModules.unit R)

end Slice

/-- The constant integral local system exists in every finite rank. -/
theorem integral_finiteFree_isLisse (X : Scheme.{u}) (ℓ r : ℕ) [Fact ℓ.Prime] :
    IsLisseOfRank (finiteFree (integralCoefficients X ℓ) r) r := by
  refine ⟨X.ProEt, id, ?_, fun U => ⟨finiteFreeRestrictionIso _ U r⟩⟩
  intro U
  apply GrothendieckTopology.covering_of_eq_top
  simp

noncomputable def trivialIntegralSheaf (X : Scheme.{u}) (ℓ r : ℕ) [Fact ℓ.Prime] :
    LisseIntegralSheaf X ℓ r :=
  ⟨finiteFree (integralCoefficients X ℓ) r, integral_finiteFree_isLisse X ℓ r⟩

end Ladic
