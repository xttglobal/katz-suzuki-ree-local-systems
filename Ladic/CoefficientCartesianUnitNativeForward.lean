/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenNativeUnitRestriction
public import Ladic.CoveringModuleNativeUnitDeckCovariance

/-! Cartesian restriction of coefficient units intertwines fixed-base
geometric forward maps. The point-map square is proved before the sheaf
comparison, so no cohomological action identity is assumed. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y V W : Scheme.{u}}
  (g : W ⟶ V) (j' : W ⟶ X) (j : V ⟶ Y) (f : X ⟶ Y)
  [IsOpenImmersion j] [IsOpenImmersion j'] (h : IsPullback g j' j f)
  (a : W ⟶ W) (b : X ⟶ X) (ha : a ≫ g = g) (hb : b ≫ f = f)
  (hab : a ≫ j' = j' ≫ b)

include hab in
theorem coefficientCartesianUnitPointMap_nativeSquare (A : V.ProEt) :
    (proetaleCartesianRestrictionObjIso g j' j f h A).hom ≫
        coefficientUnitCompositePointMap b f f hb ((proetaleCompose j).obj A) =
      coefficientUnitCompositePointMap a g g ha A ≫
        (proetaleCartesianRestrictionObjIso g j' j f h A).hom := by
  apply pullback.hom_ext
  · simp only [coefficientUnitCompositePointMap, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    change (proetaleCartesianRestrictionObjIso g j' j f h A).hom ≫
        pullback.fst (A.hom ≫ j) f =
      coefficientUnitCompositePointMap a g g ha A ≫
        (proetaleCartesianRestrictionObjIso g j' j f h A).hom ≫
          pullback.fst (A.hom ≫ j) f
    simp only [proetaleCartesianRestrictionObjIso_fst, coefficientUnitCompositePointMap,
      pullback.lift_fst]
  · simp only [coefficientUnitCompositePointMap, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    change (proetaleCartesianRestrictionObjIso g j' j f h A).hom ≫
        pullback.snd (A.hom ≫ j) f ≫ b =
      coefficientUnitCompositePointMap a g g ha A ≫
        (proetaleCartesianRestrictionObjIso g j' j f h A).hom ≫
          pullback.snd (A.hom ≫ j) f
    simp only [proetaleCartesianRestrictionObjIso_snd_assoc,
      proetaleCartesianRestrictionObjIso_snd, coefficientUnitCompositePointMap,
      pullback.lift_snd_assoc, Category.assoc]
    exact congrArg (fun t => pullback.snd A.hom g ≫ t) hab.symm

variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]

def coefficientCartesianNativeUnitIso :
    (largeCoefficientOpenRestriction L j).obj
        ((largeCoefficientPushforward L f).obj (SheafOfModules.unit (largeCoefficientRing X L))) ≅
      (largeCoefficientPushforward L g).obj (SheafOfModules.unit (largeCoefficientRing W L)) :=
  (largeCoefficientOpenRestrictionPushforwardIso L g j' j f h).app
      (SheafOfModules.unit (largeCoefficientRing X L)) ≪≫
    (largeCoefficientPushforward L g).mapIso (coefficientOpenUnitRestrictionIso L j')

theorem coefficientCartesianNativeUnitIso_sections (A : V.ProEt)
    (s : ((largeCoefficientOpenRestriction L j).obj
      ((largeCoefficientPushforward L f).obj
        (SheafOfModules.unit (largeCoefficientRing X L)))).val.obj (op A))
    (x : (pullback A.hom g : Scheme.{u})) :
    (show C((pullback A.hom g : Scheme.{u}), ULift.{u+1} L) from
      ((coefficientCartesianNativeUnitIso g j' j f h L).hom.val.app (op A)) s) x =
    (show C((pullback (A.hom ≫ j) f : Scheme.{u}), ULift.{u+1} L) from s)
      ((proetaleCartesianRestrictionObjIso g j' j f h A).hom x) := by
  let s' : C((pullback (A.hom ≫ j) f : Scheme.{u}), ULift.{u+1} L) := s
  change s' ((proetaleCartesianRestrictionObjIso g j' j f h A).hom x) = _
  rfl

include hab in
theorem coefficientCartesianNativeUnitIso_nativeForward :
    (largeCoefficientOpenRestriction L j).map
        (coefficientUnitCompositeForward L b f f hb) ≫
      (coefficientCartesianNativeUnitIso g j' j f h L).hom =
    (coefficientCartesianNativeUnitIso g j' j f h L).hom ≫
      coefficientUnitCompositeForward L a g g ha := by
  ext A s
  apply ContinuousMap.ext
  intro x
  let s' : C((pullback (A.unop.hom ≫ j) f : Scheme.{u}), ULift.{u+1} L) := s
  have hL := coefficientCartesianNativeUnitIso_sections g j' j f h L A.unop
    (((largeCoefficientOpenRestriction L j).map
      (coefficientUnitCompositeForward L b f f hb)).val.app A s) x
  have hP := coefficientUnitCompositeForward_sections L b f f hb
    ((proetaleCompose j).obj A.unop) s
    ((proetaleCartesianRestrictionObjIso g j' j f h A.unop).hom x)
  have hR := coefficientUnitCompositeForward_sections L a g g ha A.unop
    (((coefficientCartesianNativeUnitIso g j' j f h L).hom.val.app A) s) x
  have hO := coefficientCartesianNativeUnitIso_sections g j' j f h L A.unop s
    (coefficientUnitCompositePointMap a g g ha A.unop x)
  have hp := congrArg (fun t : (pullback A.unop.hom g : Scheme.{u}) ⟶
      (pullback (A.unop.hom ≫ j) f : Scheme.{u}) => s' (t x))
    (coefficientCartesianUnitPointMap_nativeSquare g j' j f h a b ha hb hab A.unop)
  exact hL.trans (hP.trans (hp.trans (hO.symm.trans hR.symm)))

end Ladic
