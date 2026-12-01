/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafSliceInverseImageRestriction
import Ladic.ContinuousSheafAdjunctionUnitComponent
import Ladic.SheafSliceProductComponent
import Ladic.ContinuousSheafPushforwardMapComponent

/-! The inverse-image restriction isomorphism is a mate of the canonical
direct-image restriction square. This computes counits locally, before a
proper-scheme gluing application. -/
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

def sheafSliceDirectImageRestrictionIso (U : C) :
    F.sheafPushforwardContinuous A J K ⋙ J.overPullback A U ≅
      K.overPullback A (F.obj U) ⋙
        (Over.post F).sheafPushforwardContinuous A (J.over U)
          (K.over (F.obj U)) := Iso.refl _

theorem sheafSliceDirectImageRestrictionIso_unit (U : C)
    (M : Sheaf J A) (N : Sheaf K A)
    (h : M ⟶ (F.sheafPushforwardContinuous A J K).obj N) :
    h ≫ (F.sheafPushforwardContinuous A J K).map
      (((Over.forgetAdjStar (F.obj U)).sheafPushforwardContinuous
        (E := A) (K.over (F.obj U)) K).unit.app N) ≫
      (sheafSliceDirectImageProductIso (J := J) (K := K) F A U).hom.app
        ((K.overPullback A (F.obj U)).obj N) =
    ((Over.forgetAdjStar U).sheafPushforwardContinuous (E := A)
      (J.over U) J).unit.app M ≫
      ((Over.star U).sheafPushforwardContinuous A J (J.over U)).map
        ((J.overPullback A U).map h ≫
          (sheafSliceDirectImageRestrictionIso F A U).hom.app N) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  simp only [GrothendieckTopology.overPullback,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    continuousSheafPushforward_map_component,
    sheafSliceDirectImageRestrictionIso, Iso.refl_hom, NatTrans.id_app,
    ObjectProperty.FullSubcategory.id_hom]
  change h.hom.app V ≫
      (((Over.forgetAdjStar (F.obj U)).sheafPushforwardContinuous
        (E := A) (K.over (F.obj U)) K).unit.app N).hom.app (F.op.obj V) ≫
      ((sheafSliceDirectImageProductIso (J := J) (K := K) F A U).hom.app
        ((K.overPullback A (F.obj U)).obj N)).hom.app V =
    (((Over.forgetAdjStar U).sheafPushforwardContinuous
      (E := A) (J.over U) J).unit.app M).hom.app V ≫
      h.hom.app (.op (U ⨯ V.unop)) ≫ 𝟙 _
  rw [Category.comp_id]
  rw [continuousSheafAdjunction_unit_component,
    continuousSheafAdjunction_unit_component,
    sheafSliceDirectImageProductIso_component (J := J) (K := K) F A U N V]
  rw [Over.forgetAdjStar_counit_app, Over.forgetAdjStar_counit_app,
    ← N.obj.map_comp, ← op_comp]
  have hp : N.obj.map (prodComparison F U V.unop ≫ prod.snd).op =
      N.obj.map (F.map (prod.snd : U ⨯ V.unop ⟶ V.unop)).op :=
    congrArg (fun g : F.obj (U ⨯ V.unop) ⟶ F.obj V.unop => N.obj.map g.op)
      (prodComparison_snd F U V.unop)
  exact (congrArg (fun g => h.hom.app V ≫ g) hp).trans
    (h.hom.naturality (prod.snd : U ⨯ V.unop ⟶ V.unop).op).symm

theorem sheafSliceInverseImageRestrictionIso_mate (U : C)
    [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [((Over.post F).sheafPushforwardContinuous A (J.over U)
      (K.over (F.obj U))).IsRightAdjoint]
    (M : Sheaf J A) (N : Sheaf K A)
    (g : (F.sheafPullback A J K).obj M ⟶ N) :
    (K.overPullback A (F.obj U)).map g =
      (sheafSliceInverseImageRestrictionIso F A U).hom.app M ≫
        ((Functor.sheafAdjunctionContinuous (Over.post F) A (J.over U)
          (K.over (F.obj U))).homEquiv _ _).symm
          ((J.overPullback A U).map
              ((Functor.sheafAdjunctionContinuous F A J K).homEquiv _ _ g) ≫
            (sheafSliceDirectImageRestrictionIso F A U).hom.app N) := by
  let a := Functor.sheafAdjunctionContinuous F A J K
  let b := (Over.forgetAdjStar (F.obj U)).sheafPushforwardContinuous
    (E := A) (K.over (F.obj U)) K
  let c := (Over.forgetAdjStar U).sheafPushforwardContinuous (E := A) (J.over U) J
  let d := Functor.sheafAdjunctionContinuous (Over.post F) A (J.over U)
    (K.over (F.obj U))
  let e := (a.comp b).ofNatIsoRight (sheafSliceDirectImageProductIso (J := J) (K := K) F A U)
  let h := a.homEquiv _ _ g
  let k := (d.homEquiv _ _).symm
    ((J.overPullback A U).map h ≫
      (sheafSliceDirectImageRestrictionIso F A U).hom.app N)
  change (K.overPullback A (F.obj U)).map g =
    (Adjunction.leftAdjointUniq e (c.comp d)).hom.app M ≫ k
  apply (e.homEquiv _ _).injective
  rw [e.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change e.homEquiv _ _ ((K.overPullback A (F.obj U)).map g) =
    (c.comp d).homEquiv _ _ k
  have hb : b.homEquiv _ _ ((K.overPullback A (F.obj U)).map g) =
      g ≫ b.unit.app N := by
    rw [Adjunction.homEquiv_unit]
    exact (b.unit.naturality g).symm
  rw [show e = (a.comp b).ofNatIsoRight (sheafSliceDirectImageProductIso (J := J) (K := K) F A U) from rfl,
    Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv,
    Adjunction.comp_homEquiv]
  change a.homEquiv _ _ (b.homEquiv _ _ ((K.overPullback A (F.obj U)).map g)) ≫
      (sheafSliceDirectImageProductIso (J := J) (K := K) F A U).hom.app
        ((K.overPullback A (F.obj U)).obj N) = c.homEquiv _ _ (d.homEquiv _ _ k)
  rw [hb, Adjunction.homEquiv_naturality_right]
  calc
    _ = c.homEquiv _ _ ((J.overPullback A U).map h ≫
        (sheafSliceDirectImageRestrictionIso F A U).hom.app N) := by
      simpa only [h, a, b, c, Adjunction.homEquiv_unit, Category.assoc] using
        sheafSliceDirectImageRestrictionIso_unit F A U M N h
    _ = _ := congrArg (c.homEquiv _ _)
      (show (J.overPullback A U).map h ≫
        (sheafSliceDirectImageRestrictionIso F A U).hom.app N = d.homEquiv _ _ k from
          (Equiv.apply_symm_apply _ _).symm)

end Ladic
