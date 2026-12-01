/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FixedBoundaryUnitForwardSections

/-! The geometric forward action on the pushforward of a fixed boundary
coefficient line. Its compatibility is the already proved forward-unit
composition equation, without choosing an identity action. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Z : Scheme.{u}} (i : Z ⟶ X) (a : X ⟶ X) (h : i ≫ a = i)

def fixedBoundaryCoefficientPushforwardTransportIso :
    (largeCoefficientPushforward L a).obj
        ((largeCoefficientPushforward L i).obj
          (SheafOfModules.unit (largeCoefficientRing Z L))) ≅
      (largeCoefficientPushforward L i).obj
        (SheafOfModules.unit (largeCoefficientRing Z L)) :=
  (largeCoefficientPushforwardCompIso L i a).app
      (SheafOfModules.unit (largeCoefficientRing Z L)) ≪≫
    (eqToIso (congrArg (largeCoefficientPushforward L) h)).app
      (SheafOfModules.unit (largeCoefficientRing Z L))

theorem fixedBoundaryCoefficientPushforwardTransportIso_forward :
    SheafOfModules.unitToPushforwardObjUnit
        (coefficientBaseChange a (ULift.{u+1} L)) ≫
      (largeCoefficientPushforward L a).map
        (SheafOfModules.unitToPushforwardObjUnit
          (coefficientBaseChange i (ULift.{u+1} L))) ≫
      (fixedBoundaryCoefficientPushforwardTransportIso L i a h).hom =
      SheafOfModules.unitToPushforwardObjUnit
        (coefficientBaseChange i (ULift.{u+1} L)) := by
  simpa only [fixedBoundaryCoefficientPushforwardTransportIso,
    Iso.trans_hom, Iso.app_hom, Category.assoc] using
      fixedBoundaryCoefficientUnit_forwardSections L i a h

theorem fixedBoundaryCoefficientPushforwardTransportIso_inv_forward :
    SheafOfModules.unitToPushforwardObjUnit
        (coefficientBaseChange i (ULift.{u+1} L)) ≫
      (fixedBoundaryCoefficientPushforwardTransportIso L i a h).inv =
    SheafOfModules.unitToPushforwardObjUnit
        (coefficientBaseChange a (ULift.{u+1} L)) ≫
      (largeCoefficientPushforward L a).map
        (SheafOfModules.unitToPushforwardObjUnit
          (coefficientBaseChange i (ULift.{u+1} L))) := by
  apply (cancel_mono (fixedBoundaryCoefficientPushforwardTransportIso L i a h).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (fixedBoundaryCoefficientPushforwardTransportIso_forward L i a h).symm

end Ladic
