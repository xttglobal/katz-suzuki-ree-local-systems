/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricTensorFrameDifference
import Ladic.NativeGeometricFrameDifferenceCoordinate

/-! Frame differences are evaluated before specializing the line. Both
the refined-frame coefficient and tensor formula use the original frame
torsor action. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme) (M N : NativeGeometricLine X)

def nativeGeometricLineFrameTransition (A B : X.Opens)
    (pA : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op A))
    (pB : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op B)) : Γ(X, A ⊓ B) := by
  let P := nativeGeometricLineFrameTorsor X M
  let p := P.carrier.obj.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op pB
  let q := P.carrier.obj.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op pA
  let a : (Γ(X, A ⊓ B))ˣ := (P.difference p q : Additive ((Γ(X, A ⊓ B))ˣ)).toMul
  exact a.val

attribute [local irreducible] nativeGeometricLineFrameTransition

theorem nativeGeometricLineFrameTransition_coordinate (A B : X.Opens)
    (eA : M.val.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.val.over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B)) :
    nativeGeometricLineFrameTransition X M A B
        (moduleFrameOfTrivialization X.sheaf M.val A eA.symm)
        (moduleFrameOfTrivialization X.sheaf M.val B eB.symm) =
      nativeOverUnitEndomorphismCoefficient (A ⊓ B)
        ((localLineRefinementIso M.val (homOfLE inf_le_left) eA).inv ≫
          (localLineRefinementIso M.val (homOfLE inf_le_right) eB).hom) := by
  unfold nativeGeometricLineFrameTransition
  exact nativeGeometricFrameDifferenceCoordinate X M
    (homOfLE inf_le_left) (homOfLE inf_le_right) eA eB

end Ladic
