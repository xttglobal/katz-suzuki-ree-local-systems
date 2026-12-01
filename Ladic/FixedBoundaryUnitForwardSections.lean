/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientUnitComposition

/-! The forward ring-unit section is compatible with a fixed inclusion.
This computes in geometric direct image before taking an adjunction
transpose; no inverse-image component formula or chosen trivial boundary
action is used. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Z : Scheme.{u}}

theorem largeCoefficientUnitToPushforward_morphismEq
    {f g : Z ⟶ X} (h : f = g) :
    SheafOfModules.unitToPushforwardObjUnit
        (coefficientBaseChange f (ULift.{u+1} L)) ≫
      (eqToIso (congrArg (largeCoefficientPushforward L) h)).hom.app
        (SheafOfModules.unit (largeCoefficientRing Z L)) =
      SheafOfModules.unitToPushforwardObjUnit
        (coefficientBaseChange g (ULift.{u+1} L)) := by
  cases h
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  exact Category.comp_id (SheafOfModules.unitToPushforwardObjUnit
    (coefficientBaseChange f (ULift.{u+1} L)))

theorem fixedBoundaryCoefficientUnit_forwardSections
    (i : Z ⟶ X) (a : X ⟶ X) (h : i ≫ a = i) :
    SheafOfModules.unitToPushforwardObjUnit
        (coefficientBaseChange a (ULift.{u+1} L)) ≫
      (largeCoefficientPushforward L a).map
        (SheafOfModules.unitToPushforwardObjUnit
          (coefficientBaseChange i (ULift.{u+1} L))) ≫
      (largeCoefficientPushforwardCompIso L i a).hom.app
        (SheafOfModules.unit (largeCoefficientRing Z L)) ≫
      (eqToIso (congrArg (largeCoefficientPushforward L) h)).hom.app
        (SheafOfModules.unit (largeCoefficientRing Z L)) =
      SheafOfModules.unitToPushforwardObjUnit
        (coefficientBaseChange i (ULift.{u+1} L)) := by
  calc
    _ = SheafOfModules.unitToPushforwardObjUnit
          (coefficientBaseChange (i ≫ a) (ULift.{u+1} L)) ≫
        (eqToIso (congrArg (largeCoefficientPushforward L) h)).hom.app
          (SheafOfModules.unit (largeCoefficientRing Z L)) := by
      simpa only [Category.assoc] using congrArg
        (fun q : SheafOfModules.unit (largeCoefficientRing X L) ⟶
            (largeCoefficientPushforward L (i ≫ a)).obj
              (SheafOfModules.unit (largeCoefficientRing Z L)) =>
          q ≫ (eqToIso (congrArg (largeCoefficientPushforward L) h)).hom.app
            (SheafOfModules.unit (largeCoefficientRing Z L)))
        (largeCoefficientUnitToPushforward_comp L i a)
    _ = _ := largeCoefficientUnitToPushforward_morphismEq L h

end Ladic
