/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricTensorPowerFrame
import Ladic.NativeGeometricLineFrameTransition

/-! The tensor-power frames commute with restrictions, so their two-open
transition is the power of the original transition. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem nativeGeometricUnitLineFrame_restrict (X : Scheme.{u})
    {U V : X.Opens} (f : V ⟶ U) :
    (moduleLineFrameSheaf X.sheaf (nativeGeometricLineUnit X).val).obj.map f.op
      (nativeGeometricUnitLineFrame X U) = nativeGeometricUnitLineFrame X V := by
  apply Subtype.ext
  change (X.presheaf.map f.op) (1 : Γ(X, U)) = (1 : Γ(X, V))
  exact (X.presheaf.map f.op).hom.map_one

theorem nativeGeometricTensorPowerFrame_restrict (X : Scheme.{u})
    (M : NativeGeometricLine X) {U V : X.Opens} (f : V ⟶ U)
    (p : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op U)) (n : ℕ) :
    (moduleLineFrameSheaf X.sheaf (nativeGeometricLineTensorPower X M n).val).obj.map f.op
      (nativeGeometricTensorPowerFrame X M U p n) =
    nativeGeometricTensorPowerFrame X M V
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map f.op p) n := by
  induction n with
  | zero => exact nativeGeometricUnitLineFrame_restrict X f
  | succ n ih =>
      change (moduleLineFrameSheaf X.sheaf
          (moduleTensor (R := X.sheaf.obj)
            (nativeGeometricLineTensorPower X M n).val M.val)).obj.map f.op
          (moduleTensorLineFrame X.sheaf
            (nativeGeometricLineTensorPower X M n).val M.val U
            (nativeGeometricTensorPowerFrame X M U p n) p) = _
      rw [moduleTensorLineFrame_restrict, ih]
      rfl

theorem nativeGeometricLineFrameTransition_tensorPower (X : Scheme.{u})
    (M : NativeGeometricLine X) (A B : X.Opens)
    (p : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op A))
    (q : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op B)) (n : ℕ) :
    nativeGeometricLineFrameTransition X (nativeGeometricLineTensorPower X M n) A B
      (nativeGeometricTensorPowerFrame X M A p n)
      (nativeGeometricTensorPowerFrame X M B q n) =
    nativeGeometricLineFrameTransition X M A B p q ^ n := by
  unfold nativeGeometricLineFrameTransition
  change ((nativeGeometricLineFrameTorsor X
      (nativeGeometricLineTensorPower X M n)).difference
      ((moduleLineFrameSheaf X.sheaf (nativeGeometricLineTensorPower X M n).val).obj.map
        (homOfLE (inf_le_right : A ⊓ B ≤ B)).op
        (nativeGeometricTensorPowerFrame X M B q n))
      ((moduleLineFrameSheaf X.sheaf (nativeGeometricLineTensorPower X M n).val).obj.map
        (homOfLE (inf_le_left : A ⊓ B ≤ A)).op
        (nativeGeometricTensorPowerFrame X M A p n))).toMul.val =
    ((nativeGeometricLineFrameTorsor X M).difference
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map
        (homOfLE (inf_le_right : A ⊓ B ≤ B)).op q)
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map
        (homOfLE (inf_le_left : A ⊓ B ≤ A)).op p)).toMul.val ^ n
  rw [nativeGeometricTensorPowerFrame_restrict,
    nativeGeometricTensorPowerFrame_restrict,
    nativeGeometricTensorPowerFrame_difference]
  let d : Additive ((Γ(X, A ⊓ B))ˣ) := (nativeGeometricLineFrameTorsor X M).difference
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map
        (homOfLE (inf_le_right : A ⊓ B ≤ B)).op q)
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map
        (homOfLE (inf_le_left : A ⊓ B ≤ A)).op p)
  change (d.toMul ^ n).val = d.toMul.val ^ n
  rfl

end Ladic
