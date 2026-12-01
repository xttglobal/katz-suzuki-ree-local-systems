/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafSliceInverseImageMate

/-! The same inverse-image counit can be computed after passing to a
slice. This is the local counit boundary needed for gluing classical
torsor carriers beyond affine schemes. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits
universe u₁ v₁ u₂ v₂ u₃ v₃
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
  {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (F : C ⥤ D) [PreservesFiniteLimits F] [F.IsContinuous J K]
  (A : Type u₃) [Category.{v₃} A]

theorem sheafSliceInverseImageRestrictionIso_counit (U : C)
    [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [((Over.post F).sheafPushforwardContinuous A (J.over U)
      (K.over (F.obj U))).IsRightAdjoint]
    (N : Sheaf K A) :
    (K.overPullback A (F.obj U)).map
        ((Functor.sheafAdjunctionContinuous F A J K).counit.app N) =
      (sheafSliceInverseImageRestrictionIso F A U).hom.app
          ((F.sheafPushforwardContinuous A J K).obj N) ≫
        ((Over.post F).sheafPullback A (J.over U) (K.over (F.obj U))).map
          ((sheafSliceDirectImageRestrictionIso F A U).hom.app N) ≫
        (Functor.sheafAdjunctionContinuous (Over.post F) A (J.over U)
          (K.over (F.obj U))).counit.app ((K.overPullback A (F.obj U)).obj N) := by
  let a := Functor.sheafAdjunctionContinuous F A J K
  have hc : a.homEquiv ((F.sheafPushforwardContinuous A J K).obj N) N
      (a.counit.app N) =
      𝟙 ((F.sheafPushforwardContinuous A J K).obj N) := by
    rw [← a.homEquiv_symm_id N]
    exact Equiv.apply_symm_apply _ _
  have h := sheafSliceInverseImageRestrictionIso_mate F A U
    ((F.sheafPushforwardContinuous A J K).obj N) N (a.counit.app N)
  change (Functor.sheafAdjunctionContinuous F A J K).homEquiv
    ((F.sheafPushforwardContinuous A J K).obj N) N (a.counit.app N) = _ at hc
  rw [hc, (J.overPullback A U).map_id, Category.id_comp,
    Adjunction.homEquiv_counit] at h
  exact h

end Ladic
