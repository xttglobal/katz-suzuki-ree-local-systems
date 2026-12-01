/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SliceBaseChange
import Mathlib.CategoryTheory.Sites.Pullback

/-! The inverse-image restriction isomorphism for arbitrary sheaves.
This uses adjunctions and finite-limit slice products, rather than
inferring inverse-image base change from a commuting direct-image square
alone. -/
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

def sheafSliceDirectImageProductIso (U : C) :
    (Over.star (F.obj U)).sheafPushforwardContinuous A K (K.over (F.obj U)) ⋙
      F.sheafPushforwardContinuous A J K ≅
      (Over.post F).sheafPushforwardContinuous A (J.over U) (K.over (F.obj U)) ⋙
        (Over.star U).sheafPushforwardContinuous A J (J.over U) := by
  letI := Functor.isContinuous_comp F (Over.star (F.obj U)) J K (K.over (F.obj U))
  letI := Functor.isContinuous_comp (Over.star U) (Over.post F) J (J.over U)
    (K.over (F.obj U))
  exact Functor.sheafPushforwardContinuousComp F (Over.star (F.obj U)) A J K
      (K.over (F.obj U)) ≪≫
    Functor.sheafPushforwardContinuousIso (overStarBaseChangeIso F U).symm A J
      (K.over (F.obj U)) ≪≫
    (Functor.sheafPushforwardContinuousComp (Over.star U) (Over.post F) A J
      (J.over U) (K.over (F.obj U))).symm

def sheafSliceInverseImageRestrictionIso (U : C)
    [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [((Over.post F).sheafPushforwardContinuous A (J.over U)
      (K.over (F.obj U))).IsRightAdjoint] :
    F.sheafPullback A J K ⋙ K.overPullback A (F.obj U) ≅
      J.overPullback A U ⋙
        (Over.post F).sheafPullback A (J.over U) (K.over (F.obj U)) :=
  Adjunction.leftAdjointUniq
    (((Functor.sheafAdjunctionContinuous F A J K).comp
      ((Over.forgetAdjStar (F.obj U)).sheafPushforwardContinuous
        (E := A) (K.over (F.obj U)) K)).ofNatIsoRight
          (sheafSliceDirectImageProductIso F A U))
    (((Over.forgetAdjStar U).sheafPushforwardContinuous (E := A) (J.over U) J).comp
      (Functor.sheafAdjunctionContinuous (Over.post F) A (J.over U)
        (K.over (F.obj U))))

end Ladic
