/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLineFrameTransition
import Ladic.NativeGeometricLineFrameTorsorCarrier
import Ladic.NativeGeometricTensorFrameDifferenceCoefficient

/-! The two-open tensor frame ratio is computed before any Cartier ideal,
inverse pairing, or chosen local trivialization is substituted. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{0}) (M N : NativeGeometricLine X)

theorem nativeGeometricLineFrameTransition_tensor (A B : X.Opens)
    (pA : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op A))
    (pB : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op B))
    (qA : (moduleLineFrameSheaf X.sheaf N.val).obj.obj (op A))
    (qB : (moduleLineFrameSheaf X.sheaf N.val).obj.obj (op B)) :
    nativeGeometricLineFrameTransition X (nativeGeometricLineTensor X M N) A B
        (moduleTensorLineFrame X.sheaf M.val N.val A pA qA)
        (moduleTensorLineFrame X.sheaf M.val N.val B pB qB) =
      nativeGeometricLineFrameTransition X M A B pA pB *
        nativeGeometricLineFrameTransition X N A B qA qB := by
  let W := A ⊓ B
  let i : W ⟶ A := homOfLE inf_le_left
  let j : W ⟶ B := homOfLE inf_le_right
  let p₀ := (moduleLineFrameSheaf X.sheaf M.val).obj.map j.op pB
  let p₁ := (moduleLineFrameSheaf X.sheaf M.val).obj.map i.op pA
  let q₀ := (moduleLineFrameSheaf X.sheaf N.val).obj.map j.op qB
  let q₁ := (moduleLineFrameSheaf X.sheaf N.val).obj.map i.op qA
  have hB : (moduleLineFrameSheaf X.sheaf (nativeGeometricLineTensor X M N).val).obj.map j.op
      (moduleTensorLineFrame X.sheaf M.val N.val B pB qB) =
      moduleTensorLineFrame X.sheaf M.val N.val W p₀ q₀ :=
    moduleTensorLineFrame_restrict X.sheaf M.val N.val j pB qB
  have hA : (moduleLineFrameSheaf X.sheaf (nativeGeometricLineTensor X M N).val).obj.map i.op
      (moduleTensorLineFrame X.sheaf M.val N.val A pA qA) =
      moduleTensorLineFrame X.sheaf M.val N.val W p₁ q₁ :=
    moduleTensorLineFrame_restrict X.sheaf M.val N.val i pA qA
  have hc := nativeGeometricTensorFrameDifferenceCoefficient X M N W p₀ p₁ q₀ q₁
  simp only [nativeGeometricLineFrameTransition, nativeGeometricLineFrameTorsor_restrict]
  rw [hB, hA]
  exact hc

end Ladic
