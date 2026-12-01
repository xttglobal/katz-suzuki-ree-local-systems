/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLineFrameClass
import Ladic.AbelianTorsorDifference
import Ladic.NativeOverRefinedFrameCoefficient
import Ladic.NativeOverFrameBinarySection

/-! The unique translation in the frame torsor is the coefficient of the
specified refined slice-frame transition. The coefficient is derived
from the original action. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme) (M : NativeGeometricLine X)

theorem nativeGeometricFrameDifferenceCoordinate
    {A B W : X.Opens} (i : W ⟶ A) (j : W ⟶ B)
    (eA : M.val.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.val.over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B)) :
    (show (Γ(X, W))ˣ from
      ((nativeGeometricLineFrameTorsor X M).difference
        ((moduleLineFrameSheaf X.sheaf M.val).obj.map j.op
          (moduleFrameOfTrivialization X.sheaf M.val B eB.symm))
        ((moduleLineFrameSheaf X.sheaf M.val).obj.map i.op
          (moduleFrameOfTrivialization X.sheaf M.val A eA.symm)) :
        Additive ((Γ(X, W))ˣ)).toMul).val =
      nativeOverUnitEndomorphismCoefficient W
        ((localLineRefinementIso M.val i eA).inv ≫
          (localLineRefinementIso M.val j eB).hom) := by
  let P := nativeGeometricLineFrameTorsor X M
  let p := (moduleLineFrameSheaf X.sheaf M.val).obj.map j.op
    (moduleFrameOfTrivialization X.sheaf M.val B eB.symm)
  let q := (moduleLineFrameSheaf X.sheaf M.val).obj.map i.op
    (moduleFrameOfTrivialization X.sheaf M.val A eA.symm)
  let a : (Γ(X, W))ˣ := (P.difference p q : Additive ((Γ(X, W))ˣ)).toMul
  let r : Γ(X, W) := a.val
  let pv : M.val.val.obj (op W) := p.val
  let qv : M.val.val.obj (op W) := q.val
  letI : Module (Γ(X, W)) (M.val.val.obj (op W)) :=
    (M.val.val.obj (op W)).isModule
  let VA : Over A := Over.mk i
  let VB : Over B := Over.mk j
  have hA : qv = eA.inv.val.app (op VA) (1 : Γ(X, W)) := by
    change M.val.val.map i.op
      (eA.inv.val.app (op (Over.mk (𝟙 A))) (1 : Γ(X, A))) = _
    have h := nativeOverUnitModuleMap_topRestriction M.val A eA.inv VA (1 : Γ(X, A))
    change M.val.val.map i.op
      (eA.inv.val.app (op (Over.mk (𝟙 A))) (1 : Γ(X, A))) =
        eA.inv.val.app (op VA) (X.presheaf.map i.op (1 : Γ(X, A))) at h
    simpa only [map_one] using h
  have hB : pv = eB.inv.val.app (op VB) (1 : Γ(X, W)) := by
    change M.val.val.map j.op
      (eB.inv.val.app (op (Over.mk (𝟙 B))) (1 : Γ(X, B))) = _
    have h := nativeOverUnitModuleMap_topRestriction M.val B eB.inv VB (1 : Γ(X, B))
    change M.val.val.map j.op
      (eB.inv.val.app (op (Over.mk (𝟙 B))) (1 : Γ(X, B))) =
        eB.inv.val.app (op VB) (X.presheaf.map j.op (1 : Γ(X, B))) at h
    simpa only [map_one] using h
  have hb : eB.hom.val.app (op VB) pv = (1 : Γ(X, W)) := by
    exact (congrArg (eB.hom.val.app (op VB)) hB).trans
      (congrArg (fun t : SheafOfModules.unit (X.ringCatSheaf.over B) ⟶
        SheafOfModules.unit (X.ringCatSheaf.over B) =>
          t.val.app (op VB) (1 : Γ(X, W))) eB.inv_hom_id)
  have ha : r • pv = qv := by
    have hp : moduleFrameUnitAction X.sheaf M.val (op W) a p = q :=
      P.difference_act p q
    have h := congrArg
      (fun x : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op W) =>
        (show M.val.val.obj (op W) from x.val)) hp
    change r • pv = qv at h
    exact h
  have hs := (eB.hom.val.app (op VB)).hom.map_smul r pv
  have hr : r = eB.hom.val.app (op VB) qv := by
    have h := hs.symm.trans (congrArg (eB.hom.val.app (op VB)) ha)
    simpa only [hb, smul_eq_mul, mul_one] using h
  exact hr.trans ((congrArg (eB.hom.val.app (op VB)) hA).trans
    (nativeOverRefinedFrameCoefficient M.val i j eA eB).symm)

end Ladic
