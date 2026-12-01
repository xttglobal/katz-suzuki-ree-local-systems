/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafSliceInverseImageRestriction

/-! The component of the product direct-image isomorphism. Its
functor-composition isomorphisms contribute identity factors, so the raw
component formula is proved before use in the mate calculation. -/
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

theorem sheafSliceDirectImageProductIso_component (U : C) (N : Sheaf K A)
    (V : Cᵒᵖ) :
    (((sheafSliceDirectImageProductIso (J := J) (K := K) F A U).hom.app
      ((K.overPullback A (F.obj U)).obj N)).hom.app V) =
      N.obj.map (prodComparison F U V.unop).op := by
  dsimp only [sheafSliceDirectImageProductIso,
    Functor.sheafPushforwardContinuousComp, Functor.sheafPushforwardContinuousIso,
    Functor.sheafPushforwardContinuousNatTrans, overStarBaseChangeIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    Functor.whiskerRight_app, NatTrans.op_app, NatIso.ofComponents_hom_app]
  dsimp only [GrothendieckTopology.overPullback,
    Functor.sheafPushforwardContinuous, sheafToPresheaf, ObjectProperty.lift,
    Over.forget]
  simp only [Functor.comp_obj, Functor.comp_map, Over.isoMk_hom_left,
    PreservesLimitPair.iso_hom]
  change 𝟙 _ ≫ N.obj.map (prodComparison F U V.unop).op ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

end Ladic
