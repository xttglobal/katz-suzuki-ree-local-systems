/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafSliceInverseImageCounit
import Mathlib.CategoryTheory.Sites.LocalProperties

/-! Canonical inverse-image counit detection on slice covers. The
comparison morphism is the original counit. The local hypothesis is
invertibility of the original slice counit, not a chosen compatibility map. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits
universe u₁ v₁ u₂ v₂ u₃ v₃ u₄
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
  {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (F : C ⥤ D) [PreservesFiniteLimits F] [F.IsContinuous J K]
  (A : Type u₃) [Category.{v₃} A]
  [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]

theorem sheafInverseImage_counit_isIso_of_sliceCover
    {I : Type u₄} (U : I → C) (hU : J.CoversTop U)
    [∀ i, ((Over.post F).sheafPushforwardContinuous A (J.over (U i))
      (K.over (F.obj (U i)))).IsRightAdjoint]
    (N : Sheaf K A)
    (hN : ∀ i, IsIso ((Functor.sheafAdjunctionContinuous (Over.post F) A
      (J.over (U i)) (K.over (F.obj (U i)))).counit.app
        ((K.overPullback A (F.obj (U i))).obj N))) :
    IsIso ((Functor.sheafAdjunctionContinuous F A J K).counit.app N) := by
  apply Sheaf.isIso_of_coversTop (coversTop_baseChange F hU)
  intro i
  letI := hN i
  rw [sheafSliceInverseImageRestrictionIso_counit F A (U i) N]
  infer_instance

end Ladic
