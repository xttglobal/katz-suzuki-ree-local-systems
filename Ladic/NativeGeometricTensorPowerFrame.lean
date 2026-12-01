/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricPicardTorsion
import Ladic.NativeGeometricTensorFrameDifference

/-! Tensor powers of local frames and their torsor differences. These supply
the transition-power input for the rational base Picard argument. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

def nativeGeometricUnitLineFrame (X : Scheme.{u}) (U : X.Opens) :
    (moduleLineFrameSheaf X.sheaf (nativeGeometricLineUnit X).val).obj.obj (op U) :=
  moduleFrameOfTrivialization X.sheaf (nativeGeometricLineUnit X).val U (Iso.refl _)

def nativeGeometricTensorPowerFrame (X : Scheme.{u}) (M : NativeGeometricLine X)
    (U : X.Opens) (p : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op U)) :
    (n : ℕ) →
      (moduleLineFrameSheaf X.sheaf (nativeGeometricLineTensorPower X M n).val).obj.obj
        (op U)
  | 0 => nativeGeometricUnitLineFrame X U
  | n + 1 => moduleTensorLineFrame X.sheaf
      (nativeGeometricLineTensorPower X M n).val M.val U
      (nativeGeometricTensorPowerFrame X M U p n) p

theorem nativeGeometricTensorPowerFrame_difference (X : Scheme.{u})
    (M : NativeGeometricLine X) (U : X.Opens)
    (p q : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op U)) (n : ℕ) :
    (nativeGeometricLineFrameTorsor X (nativeGeometricLineTensorPower X M n)).difference
        (nativeGeometricTensorPowerFrame X M U p n)
        (nativeGeometricTensorPowerFrame X M U q n) =
      n • (nativeGeometricLineFrameTorsor X M).difference p q := by
  induction n with
  | zero =>
      change (nativeGeometricLineFrameTorsor X (nativeGeometricLineUnit X)).difference
          (nativeGeometricUnitLineFrame X U) (nativeGeometricUnitLineFrame X U) = _
      rw [AbelianSheafTorsor.difference_self, zero_nsmul]
  | succ n ih =>
      change (nativeGeometricLineFrameTorsor X
          (nativeGeometricLineTensor X (nativeGeometricLineTensorPower X M n) M)).difference
          (moduleTensorLineFrame X.sheaf
            (nativeGeometricLineTensorPower X M n).val M.val U
            (nativeGeometricTensorPowerFrame X M U p n) p)
          (moduleTensorLineFrame X.sheaf
            (nativeGeometricLineTensorPower X M n).val M.val U
            (nativeGeometricTensorPowerFrame X M U q n) q) = _
      rw [nativeGeometricTensorFrameDifference, ih, succ_nsmul]

end Ladic
