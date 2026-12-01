/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafSliceInverseImageMate
import Mathlib.CategoryTheory.Sites.LocalProperties

/-! The inverse-image unit is the unit on each slice under the restriction
isomorphism. Its invertibility is detected on a cover. -/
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

theorem sheafSliceInverseImageRestrictionIso_unit (U : C)
    [((Over.post F).sheafPushforwardContinuous A (J.over U)
      (K.over (F.obj U))).IsRightAdjoint]
    (M : Sheaf J A) :
    (J.overPullback A U).map
        ((Functor.sheafAdjunctionContinuous F A J K).unit.app M) ≫
      (sheafSliceDirectImageRestrictionIso F A U).hom.app
        ((F.sheafPullback A J K).obj M) ≫
      ((Over.post F).sheafPushforwardContinuous A (J.over U)
        (K.over (F.obj U))).map
          ((sheafSliceInverseImageRestrictionIso F A U).hom.app M) =
    (Functor.sheafAdjunctionContinuous (Over.post F) A (J.over U)
      (K.over (F.obj U))).unit.app ((J.overPullback A U).obj M) := by
  let a := Functor.sheafAdjunctionContinuous F A J K
  let d := Functor.sheafAdjunctionContinuous (Over.post F) A (J.over U)
    (K.over (F.obj U))
  let α := sheafSliceInverseImageRestrictionIso (J := J) (K := K) F A U
  let G := (Over.post F).sheafPushforwardContinuous A (J.over U) (K.over (F.obj U))
  let M₀ := (J.overPullback A U).obj M
  let N₀ := (K.overPullback A (F.obj U)).obj ((F.sheafPullback A J K).obj M)
  let k : M₀ ⟶ ((Over.post F).sheafPushforwardContinuous A (J.over U)
      (K.over (F.obj U))).obj N₀ :=
    (J.overPullback A U).map (a.unit.app M) ≫
      (sheafSliceDirectImageRestrictionIso F A U).hom.app ((F.sheafPullback A J K).obj M)
  have h := sheafSliceInverseImageRestrictionIso_mate F A U M
    ((F.sheafPullback A J K).obj M) (𝟙 _)
  rw [CategoryTheory.Functor.map_id (K.overPullback A (F.obj U)),
    Adjunction.homEquiv_id] at h
  change 𝟙 N₀ = α.hom.app M ≫ (d.homEquiv M₀ N₀).symm k at h
  have hk : (d.homEquiv M₀ N₀).symm k = α.inv.app M := by
    apply (cancel_epi (α.hom.app M)).mp
    exact h.symm.trans (α.hom_inv_id_app M).symm
  have hk' : k = d.unit.app M₀ ≫ G.map (α.inv.app M) := by
    calc
      k = d.homEquiv M₀ N₀ ((d.homEquiv M₀ N₀).symm k) :=
        (Equiv.apply_symm_apply _ _).symm
      _ = d.homEquiv M₀ N₀ (α.inv.app M) := congrArg (d.homEquiv M₀ N₀) hk
      _ = _ := d.homEquiv_unit M₀ N₀ (α.inv.app M)
  rw [← Category.assoc]
  change k ≫ G.map (α.hom.app M) = d.unit.app M₀
  calc
    _ = (d.unit.app M₀ ≫ G.map (α.inv.app M)) ≫
        G.map (α.hom.app M) :=
      congrArg (fun g => g ≫ G.map (α.hom.app M)) hk'
    _ = d.unit.app M₀ ≫ G.map (α.inv.app M ≫ α.hom.app M) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun g => d.unit.app M₀ ≫ g) (G.map_comp _ _).symm)
    _ = d.unit.app M₀ ≫ G.map (𝟙 _) :=
      congrArg (fun g => d.unit.app M₀ ≫ G.map g) (α.inv_hom_id_app M)
    _ = d.unit.app M₀ ≫ 𝟙 _ :=
      congrArg (fun g => d.unit.app M₀ ≫ g) (G.map_id _)
    _ = d.unit.app M₀ := Category.comp_id _

theorem sheafInverseImage_unit_isIso_of_sliceCover
    {I : Type u₄} (U : I → C) (hU : J.CoversTop U)
    [∀ i, ((Over.post F).sheafPushforwardContinuous A (J.over (U i))
      (K.over (F.obj (U i)))).IsRightAdjoint]
    (M : Sheaf J A)
    (hM : ∀ i, IsIso ((Functor.sheafAdjunctionContinuous (Over.post F) A
      (J.over (U i)) (K.over (F.obj (U i)))).unit.app
        ((J.overPullback A (U i)).obj M))) :
    IsIso ((Functor.sheafAdjunctionContinuous F A J K).unit.app M) := by
  apply Sheaf.isIso_of_coversTop hU
  intro i
  have hi : IsIso ((J.overPullback A (U i)).map
        ((Functor.sheafAdjunctionContinuous F A J K).unit.app M) ≫
      (sheafSliceDirectImageRestrictionIso F A (U i)).hom.app
        ((F.sheafPullback A J K).obj M) ≫
      ((Over.post F).sheafPushforwardContinuous A (J.over (U i))
        (K.over (F.obj (U i)))).map
          ((sheafSliceInverseImageRestrictionIso F A (U i)).hom.app M)) := by
    rw [sheafSliceInverseImageRestrictionIso_unit F A (U i) M]
    exact hM i
  exact (isIso_comp_right_iff _ _).mp hi

end Ladic
