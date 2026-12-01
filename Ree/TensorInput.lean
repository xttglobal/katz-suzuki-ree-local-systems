/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KummerInput
public import Ladic.CoefficientTensor

@[expose] public section

/-! # The tensor-product Ree input on the multiplicative line
This is the sheaf tensor product of the quadratic coordinate line and
the cubic line of the Ree polynomial. Extension by zero, Fourier transform,
and identification of the fixed arithmetic trace remain separate steps.
-/
namespace Ree
open CategoryTheory AlgebraicGeometry Ladic
variable (K : Type) [CommRing K] [Nontrivial K] [CharP K 3]
  (ℓ : ℕ) [Fact ℓ.Prime]

noncomputable def tensorInputSheaf (n : ℕ) :
    SheafOfModules.{1}
      (coefficientRing (Spec (.of (LaurentPolynomial K))) (ULift.{1} (primeCoefficientField 3 ℓ))) :=
  coefficientTensor (quadraticInputSheaf K ℓ) (cubicInputSheaf K ℓ n)

theorem tensorInputSheaf_isLisse (n : ℕ) : IsLisseOfRank (tensorInputSheaf K ℓ n) 1 :=
  coefficientTensor_isLisseOfRank_one _ _
    (quadraticInputSheaf_isLisse K ℓ) (cubicInputSheaf_isLisse K ℓ n)
end Ree
