/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleSliceDirectImage
public import Ladic.CoefficientUnitForwardMap
public import Ladic.CoefficientOpenComposition

/-! The covering coefficient action agrees with geometric unit-forward
direct image. This identifies actions, rather than defining an action by
transporting the covering action. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]

def coefficientUnitCompositeForward
    {X Y Z : Scheme.{u}} (d : X ⟶ Y) (q : Y ⟶ Z) (r : X ⟶ Z) (h : d ≫ q = r) :
    (largeCoefficientPushforward L q).obj (SheafOfModules.unit (largeCoefficientRing Y L)) ⟶
      (largeCoefficientPushforward L r).obj (SheafOfModules.unit (largeCoefficientRing X L)) :=
  (largeCoefficientPushforward L q).map (largeCoefficientUnitForward L d) ≫
    (largeCoefficientPushforwardCompIso L d q).hom.app
      (SheafOfModules.unit (largeCoefficientRing X L)) ≫
    (eqToIso (congrArg (largeCoefficientPushforward L) h)).hom.app
      (SheafOfModules.unit (largeCoefficientRing X L))

def coefficientUnitCompositePointMap
    {X Y Z : Scheme.{u}} (d : X ⟶ Y) (q : Y ⟶ Z) (r : X ⟶ Z)
    (h : d ≫ q = r) (V : Z.ProEt) : pullback V.hom r ⟶ pullback V.hom q :=
  pullback.lift (pullback.fst V.hom r) (pullback.snd V.hom r ≫ d)
    (by rw [Category.assoc, h]; exact pullback.condition)

theorem coefficientUnitCompositeForward_sections
    {X Y Z : Scheme.{u}} (d : X ⟶ Y) (q : Y ⟶ Z) (r : X ⟶ Z)
    (h : d ≫ q = r) (V : Z.ProEt)
    (s : ((largeCoefficientPushforward L q).obj
      (SheafOfModules.unit (largeCoefficientRing Y L))).val.obj (op V))
    (x : (pullback V.hom r : Scheme.{u})) :
    (show C((pullback V.hom r : Scheme.{u}), ULift.{u+1} L) from
      ((coefficientUnitCompositeForward L d q r h).val.app (op V)) s) x =
      (show C((pullback V.hom q : Scheme.{u}), ULift.{u+1} L) from s)
        (coefficientUnitCompositePointMap d q r h V x) := by
  cases h
  let s' : C((pullback V.hom q : Scheme.{u}), ULift.{u+1} L) := s
  change s' ((pullback.fst (pullback.snd V.hom q) d).base.hom
    (((proetaleBaseChangeCompIso d q).hom.app V).left.base.hom x)) = _
  have hp : ((proetaleBaseChangeCompIso d q).hom.app V).left ≫
      pullback.fst (pullback.snd V.hom q) d =
        coefficientUnitCompositePointMap d q (d ≫ q) rfl V := by
    unfold coefficientUnitCompositePointMap
    apply pullback.hom_ext
    · rw [Category.assoc, proetaleBaseChangeCompIso_fst_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.lift_snd]
      have hw : ((proetaleBaseChangeCompIso d q).hom.app V).left ≫
          pullback.snd (pullback.snd V.hom q) d = pullback.snd V.hom (d ≫ q) := by
        simp [proetaleBaseChangeCompIso]
      exact congrArg (fun f => f ≫ d) hw
  exact congrArg (fun f : pullback V.hom (d ≫ q) ⟶ pullback V.hom q => s' (f x)) hp

theorem coveringModuleGeometricIso_sections
    {X : Scheme.{u}} (U V : X.ProEt)
    (s : (coveringModule (largeCoefficientRing X L) U).val.obj (op V))
    (x : (pullback V.hom U.hom : Scheme.{u})) :
    (show C((pullback V.hom U.hom : Scheme.{u}), ULift.{u+1} L) from
      ((coveringModuleGeometricIso U (ULift.{u+1} L)).hom.val.app (op V)) s) x =
      (show C((U ⨯ V).left, ULift.{u+1} L) from s)
        (((proetaleSliceStarIso U).inv.app V).left x) := by
  rfl

private theorem actualCoveringPointSquare
    {X : Scheme.{u}} (U V : X.ProEt) (f : U ⟶ U) :
    (prod.map f (𝟙 V)).left ≫ ((proetaleSliceStarIso U).hom.app V).left =
      ((proetaleSliceStarIso U).hom.app V).left ≫
        coefficientUnitCompositePointMap f.left U.hom U.hom f.w V := by
  unfold coefficientUnitCompositePointMap
  apply pullback.hom_ext
  · rw [Category.assoc, proetaleSliceStarIso_fst, Category.assoc, pullback.lift_fst,
      proetaleSliceStarIso_fst]
    have h := congrArg (fun g => g.left) (prod.map_snd f (𝟙 V))
    change (prod.map f (𝟙 V)).left ≫ (prod.snd : U ⨯ V ⟶ V).left =
      (prod.snd : U ⨯ V ⟶ V).left ≫ 𝟙 V.left at h
    simpa only [Category.comp_id] using h
  · have hw : ((proetaleSliceStarIso U).hom.app V).left ≫ pullback.snd V.hom U.hom =
        (prod.fst : U ⨯ V ⟶ U).left := by
      change ((proetaleProdIsoPullback U V).hom ≫
        (pullbackSymmetry U.hom V.hom).hom) ≫ pullback.snd V.hom U.hom = _
      simp only [Category.assoc, pullbackSymmetry_hom_comp_snd,
        proetaleProdIsoPullback_hom_fst]
    rw [Category.assoc, hw, Category.assoc, pullback.lift_snd, ← Category.assoc, hw]
    exact congrArg (fun g => g.left) (prod.map_fst f (𝟙 V))

theorem coveringModuleGeometricIso_nativeUnitDeck
    {X : Scheme.{u}} (U : X.ProEt) (f : U ⟶ U) :
    coveringMap (largeCoefficientRing X L) U f ≫
        (coveringModuleGeometricIso U (ULift.{u+1} L)).hom =
      (coveringModuleGeometricIso U (ULift.{u+1} L)).hom ≫
        coefficientUnitCompositeForward L f.left U.hom U.hom f.w := by
  ext V s
  apply ContinuousMap.ext
  intro x
  change (show C((pullback V.unop.hom U.hom : Scheme.{u}), ULift.{u+1} L) from
      ((coveringModuleGeometricIso U (ULift.{u+1} L)).hom.val.app V)
        (((coveringMap (largeCoefficientRing X L) U f).val.app V) s)) x =
    (show C((pullback V.unop.hom U.hom : Scheme.{u}), ULift.{u+1} L) from
      ((coefficientUnitCompositeForward L f.left U.hom U.hom f.w).val.app V)
        (((coveringModuleGeometricIso U (ULift.{u+1} L)).hom.val.app V) s)) x
  have hL := coveringModuleGeometricIso_sections L U V.unop
    (((coveringMap (largeCoefficientRing X L) U f).val.app V) s) x
  have hR := coefficientUnitCompositeForward_sections L f.left U.hom U.hom f.w V.unop
    (((coveringModuleGeometricIso U (ULift.{u+1} L)).hom.val.app V) s) x
  have hE := coveringModuleGeometricIso_sections L U V.unop s
    (coefficientUnitCompositePointMap f.left U.hom U.hom f.w V.unop x)
  have hpoint :
      (show C((U ⨯ V.unop).left, ULift.{u+1} L) from
        ((coveringMap (largeCoefficientRing X L) U f).val.app V) s)
          (((proetaleSliceStarIso U).inv.app V.unop).left x) =
      (show C((U ⨯ V.unop).left, ULift.{u+1} L) from s)
        (((proetaleSliceStarIso U).inv.app V.unop).left
          (coefficientUnitCompositePointMap f.left U.hom U.hom f.w V.unop x)) := by
    let s' : C((U ⨯ V.unop).left, ULift.{u+1} L) := s
    change s' ((prod.map f (𝟙 V.unop)).left
      (((proetaleSliceStarIso U).inv.app V.unop).left x)) =
        s' (((proetaleSliceStarIso U).inv.app V.unop).left
          (coefficientUnitCompositePointMap f.left U.hom U.hom f.w V.unop x))
    apply congrArg s'
    have hp := actualCoveringPointSquare U V.unop f
    have hi : ((proetaleSliceStarIso U).inv.app V.unop).left ≫
        (prod.map f (𝟙 V.unop)).left =
      coefficientUnitCompositePointMap f.left U.hom U.hom f.w V.unop ≫
        ((proetaleSliceStarIso U).inv.app V.unop).left := by
      let e : (U ⨯ V.unop).left ≅ (pullback V.unop.hom U.hom : Scheme.{u}) :=
        proetaleProdIsoPullback U V.unop ≪≫ pullbackSymmetry U.hom V.unop.hom
      change e.inv ≫ (prod.map f (𝟙 V.unop)).left =
        coefficientUnitCompositePointMap f.left U.hom U.hom f.w V.unop ≫ e.inv
      change (prod.map f (𝟙 V.unop)).left ≫ e.hom =
        e.hom ≫ coefficientUnitCompositePointMap f.left U.hom U.hom f.w V.unop at hp
      have h := congrArg (fun g => e.inv ≫ g ≫ e.inv) hp
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
        Category.comp_id] using h
    exact congrArg (fun g : pullback V.unop.hom U.hom ⟶ (U ⨯ V.unop).left => g x) hi
  exact hL.trans (hpoint.trans (hR.trans hE).symm)

end Ladic
