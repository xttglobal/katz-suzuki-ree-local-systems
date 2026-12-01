/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricTensorFrameDifference

/-! Original tensor-frame differences, evaluated in the original structural
ring on one open. No two-open frame construction is unfolded in the contract. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme) (M N : NativeGeometricLine X)

theorem nativeGeometricTensorFrameDifferenceCoefficient (U : X.Opens)
    (p₀ p₁ : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op U))
    (q₀ q₁ : (moduleLineFrameSheaf X.sheaf N.val).obj.obj (op U)) :
    let T := nativeGeometricLineFrameTorsor X (nativeGeometricLineTensor X M N)
    let P := nativeGeometricLineFrameTorsor X M
    let Q := nativeGeometricLineFrameTorsor X N
    let t : (Γ(X, U))ˣ := (T.difference
      (moduleTensorLineFrame X.sheaf M.val N.val U p₀ q₀)
      (moduleTensorLineFrame X.sheaf M.val N.val U p₁ q₁) :
        Additive ((Γ(X, U))ˣ)).toMul
    let a : (Γ(X, U))ˣ := (P.difference p₀ p₁ : Additive ((Γ(X, U))ˣ)).toMul
    let b : (Γ(X, U))ˣ := (Q.difference q₀ q₁ : Additive ((Γ(X, U))ˣ)).toMul
    t.val = a.val * b.val := by
  have h := congrArg (fun z : (ringUnitsSheaf X.sheaf).obj.obj (op U) =>
    (show (Γ(X, U))ˣ from (z : Additive ((Γ(X, U))ˣ)).toMul).val)
      (nativeGeometricTensorFrameDifference X M N U p₀ p₁ q₀ q₁)
  let T := nativeGeometricLineFrameTorsor X (nativeGeometricLineTensor X M N)
  let P := nativeGeometricLineFrameTorsor X M
  let Q := nativeGeometricLineFrameTorsor X N
  let t : (Γ(X, U))ˣ := (T.difference
    (moduleTensorLineFrame X.sheaf M.val N.val U p₀ q₀)
    (moduleTensorLineFrame X.sheaf M.val N.val U p₁ q₁) :
      Additive ((Γ(X, U))ˣ)).toMul
  let a : (Γ(X, U))ˣ := (P.difference p₀ p₁ : Additive ((Γ(X, U))ˣ)).toMul
  let b : (Γ(X, U))ˣ := (Q.difference q₀ q₁ : Additive ((Γ(X, U))ˣ)).toMul
  have h' : t.val = (a * b).val := h
  exact h'.trans (Units.val_mul a b)

end Ladic
