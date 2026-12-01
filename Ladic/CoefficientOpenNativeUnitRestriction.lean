/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientCartesianOpenBaseChange
public import Ladic.CoefficientUnitForwardMap

/-! Continuous coefficient units restrict to the open scheme, and the
geometric unit-forward map commutes with the Cartesian restriction
comparison. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

def coefficientOpenUnitRestrictionIso :
    (largeCoefficientOpenRestriction L j).obj
      (SheafOfModules.unit (largeCoefficientRing X L)) ≅
    SheafOfModules.unit (largeCoefficientRing U L) := Iso.refl _

theorem coefficientOpenNativeUnitRestriction_forward
    (a : U ≅ U) (b : X ≅ X) (h : a.hom ≫ j = j ≫ b.hom) :
    (largeCoefficientOpenRestriction L j).map (largeCoefficientUnitForward L b.hom) ≫
      (largeCoefficientOpenRestrictionPushforwardIso L a.hom j j b.hom
        (IsPullback.of_horiz_isIso ⟨h⟩)).hom.app
          (SheafOfModules.unit (largeCoefficientRing X L)) ≫
      (largeCoefficientPushforward L a.hom).map (coefficientOpenUnitRestrictionIso L j).hom =
    (coefficientOpenUnitRestrictionIso L j).hom ≫ largeCoefficientUnitForward L a.hom := by
  ext V
  apply ContinuousMap.ext
  intro x
  let s' : C(V.unop.left, ULift.{u+1} L) := 1
  change s' ((pullback.fst (V.unop.hom ≫ j) b.hom).base.hom
      ((proetaleCartesianRestrictionObjIso a.hom j j b.hom
        (IsPullback.of_horiz_isIso ⟨h⟩) V.unop).hom.base.hom x)) =
    s' ((pullback.fst V.unop.hom a.hom).base.hom x)
  exact congrArg (fun f : (pullback V.unop.hom a.hom : Scheme.{u}) ⟶ V.unop.left =>
    s' (f.base.hom x))
    (proetaleCartesianRestrictionObjIso_fst a.hom j j b.hom
      (IsPullback.of_horiz_isIso ⟨h⟩) V.unop)

end Ladic
