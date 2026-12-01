/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricTensorPowerFrame
import Ladic.NativePolynomialChartUnitConstants

/-! Frames of the original structural line have unit coefficients. On a
polynomial chart these coefficients are proved to be base constants. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

def nativeUnitLineFrameCoefficient (X : Scheme.{u}) (U : X.Opens)
    (p : (moduleLineFrameSheaf X.sheaf (nativeGeometricLineUnit X).val).obj.obj (op U)) :
    Γ(X, U) := p.1

theorem nativeUnitLineFrameDifference_coefficient (X : Scheme.{u}) (U : X.Opens)
    (p q : (moduleLineFrameSheaf X.sheaf (nativeGeometricLineUnit X).val).obj.obj (op U)) :
    (show (Γ(X, U))ˣ from
      ((nativeGeometricLineFrameTorsor X (nativeGeometricLineUnit X)).difference p q :
        Additive ((Γ(X, U))ˣ)).toMul).val *
      nativeUnitLineFrameCoefficient X U p = nativeUnitLineFrameCoefficient X U q := by
  have h := congrArg Subtype.val
    ((nativeGeometricLineFrameTorsor X (nativeGeometricLineUnit X)).difference_act p q)
  exact h

theorem nativeUnitLineFrame_coefficient_isUnit (X : Scheme.{u}) (U : X.Opens)
    (p : (moduleLineFrameSheaf X.sheaf (nativeGeometricLineUnit X).val).obj.obj (op U)) :
    IsUnit (nativeUnitLineFrameCoefficient X U p) := by
  let a : (Γ(X, U))ˣ :=
    ((nativeGeometricLineFrameTorsor X (nativeGeometricLineUnit X)).difference
      (nativeGeometricUnitLineFrame X U) p : Additive ((Γ(X, U))ˣ)).toMul
  have h : a.val * (1 : Γ(X, U)) = nativeUnitLineFrameCoefficient X U p :=
    nativeUnitLineFrameDifference_coefficient X U (nativeGeometricUnitLineFrame X U) p
  have h' : a.val = nativeUnitLineFrameCoefficient X U p := (mul_one a.val).symm.trans h
  exact h' ▸ a.isUnit

theorem nativePolynomialChartUnitLineFrame_coefficient_is_base_constant
    (K : Type u) [Field K] {X : Scheme.{u}}
    (i : Spec (CommRingCat.of (Polynomial K)) ⟶ X) [IsOpenImmersion i]
    (p : X ⟶ Spec (CommRingCat.of K))
    (w : i ≫ p = Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)))
    (q : (moduleLineFrameSheaf X.sheaf (nativeGeometricLineUnit X).val).obj.obj
      (op i.opensRange)) :
    ∃ a : K, a ≠ 0 ∧ nativeUnitLineFrameCoefficient X i.opensRange q =
      structuralConstantSection X (schemeGlobalConstants p) i.opensRange a :=
  nativePolynomialChartUnit_is_base_constant K i p w
    (nativeUnitLineFrameCoefficient X i.opensRange q)
    (nativeUnitLineFrame_coefficient_isUnit X i.opensRange q)

end Ladic
