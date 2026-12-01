/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.Restriction

@[expose] public section
open CategoryTheory Limits
universe u₁ v₁ u₂ v₂ u w v
namespace Ladic
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
set_option backward.isDefEq.respectTransparency false

/-- Direct image preserves limits independently of inverse-image existence
in the chosen coefficient universe. -/
noncomputable instance modulePushforwardPreservesLimitsOfShape
    (A : Type w) [Category.{v} A] [Small.{u} A] :
    PreservesLimitsOfShape A (SheafOfModules.pushforward.{u} φ) where
  preservesLimit {T} := {
    preserves := fun {c} hc => ⟨by
      apply isLimitOfReflects (SheafOfModules.forget S)
      apply PresheafOfModules.evaluationJointlyReflectsLimits
      intro V
      exact isLimitOfPreserves
        (SheafOfModules.evaluation R (F.op.obj V) ⋙
          ModuleCat.restrictScalars (φ.hom.app V).hom) hc⟩ }
end Ladic
