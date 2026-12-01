/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOverUnitEndomorphismCoordinate
import Mathlib.AlgebraicGeometry.FunctionField

/-! The transition between slice frames is a unit of the original
section ring. Its rational image is nonzero in the function field. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} (U : X.Opens)

theorem nativeOverUnitIsoCoefficient_isUnit
    (e : SheafOfModules.unit (X.ringCatSheaf.over U) ≅
      SheafOfModules.unit (X.ringCatSheaf.over U)) :
    IsUnit (nativeOverUnitEndomorphismCoefficient U e.hom) := by
  let r := nativeOverUnitEndomorphismCoefficient U e.hom
  let s := nativeOverUnitEndomorphismCoefficient U e.inv
  have h := congrArg
    (fun f : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶
      SheafOfModules.unit (X.ringCatSheaf.over U) =>
        (show Γ(X, U) from f.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U)))) e.inv_hom_id
  change (show Γ(X, U) from e.hom.val.app (op (Over.mk (𝟙 U))) s) =
    (1 : Γ(X, U)) at h
  have hc := nativeOverUnitEndomorphismCoefficient_apply U e.hom
    (Over.mk (𝟙 U)) s
  have hi := ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) r
  change X.presheaf.map (𝟙 U).op r = r at hi
  have hs : s * r = 1 := by
    have hc' : e.hom.val.app (op (Over.mk (𝟙 U))) s = s * r :=
      hc.trans (congrArg (fun z : Γ(X, U) => s * z) hi)
    exact hc'.symm.trans h
  exact isUnit_iff_exists_inv.mpr ⟨s, (mul_comm r s).trans hs⟩

def nativeOverLineFrameTransitionUnit (M : X.Modules)
    (e f : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) : Γ(X, U)ˣ :=
  (nativeOverUnitIsoCoefficient_isUnit U (e.symm ≪≫ f)).unit

theorem nativeOverLineFrameTransition_rational_ne_zero [IsIntegral X] [Nonempty U]
    (M : X.Modules)
    (e f : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    X.germToFunctionField U
      (nativeOverLineFrameTransitionUnit U M e f : Γ(X, U)) ≠ 0 := by
  exact (isUnit_iff_ne_zero.mp
    ((nativeOverLineFrameTransitionUnit U M e f).isUnit.map
      (X.germToFunctionField U).hom))

end Ladic
