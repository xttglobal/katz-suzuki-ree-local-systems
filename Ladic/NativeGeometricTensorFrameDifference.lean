/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLineFrameClass
import Ladic.ModuleTensorLineFrames
import Ladic.AbelianTorsorDifference

/-! The transition of the tensor frame is the product of the factor
transitions. This is a statement about the frame torsors, including
sheaf tensoring. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (X : Scheme.{u}) (M N : NativeGeometricLine X)

theorem nativeGeometricTensorFrameDifference (U : X.Opens)
    (p₀ p₁ : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op U))
    (q₀ q₁ : (moduleLineFrameSheaf X.sheaf N.val).obj.obj (op U)) :
    (nativeGeometricLineFrameTorsor X (nativeGeometricLineTensor X M N)).difference
        (moduleTensorLineFrame X.sheaf M.val N.val U p₀ q₀)
        (moduleTensorLineFrame X.sheaf M.val N.val U p₁ q₁) =
      (nativeGeometricLineFrameTorsor X M).difference p₀ p₁ +
        (nativeGeometricLineFrameTorsor X N).difference q₀ q₁ := by
  let P := nativeGeometricLineFrameTorsor X M
  let Q := nativeGeometricLineFrameTorsor X N
  let T := nativeGeometricLineFrameTorsor X (nativeGeometricLineTensor X M N)
  let a := P.difference p₀ p₁
  let b := Q.difference q₀ q₁
  let au : (Γ(X, U))ˣ := (a : Additive ((Γ(X, U))ˣ)).toMul
  let bu : (Γ(X, U))ˣ := (b : Additive ((Γ(X, U))ˣ)).toMul
  have hp : moduleFrameUnitAction X.sheaf M.val (op U) au p₀ = p₁ :=
    P.difference_act p₀ p₁
  have hq : moduleFrameUnitAction X.sheaf N.val (op U) bu q₀ = q₁ :=
    Q.difference_act q₀ q₁
  apply T.difference_eq
  change moduleFrameUnitAction X.sheaf (moduleTensor (R := X.sheaf.obj) M.val N.val)
      (op U) (au * bu)
      (moduleTensorLineFrame X.sheaf M.val N.val U p₀ q₀) =
    moduleTensorLineFrame X.sheaf M.val N.val U p₁ q₁
  exact (moduleTensorLineFrame_unitAction X.sheaf M.val N.val U
    au bu p₀ q₀).symm.trans
      (congrArg₂ (moduleTensorLineFrame X.sheaf M.val N.val U) hp hq)

end Ladic
