/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateAtlasKaehler
public import Ladic.RationalDerivativeChainRule

/-! Every quotient chart has a nonzero Wronskian, including the inverse
source and target charts. This follows from the original proved
separability and the chain rule. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

theorem reeIntermediateAtlasCoordinate_derivative_ne_zero (n : ℕ) (s t : Bool) :
    Ladic.rationalDerivative (LaurentTower.Constants n)
      (reeIntermediateAtlasCoordinate n s t) ≠ 0 := by
  have hf : Ladic.rationalDerivative (LaurentTower.Constants n)
      (reeIntermediateCoordinate n) ≠ 0 :=
    Ladic.rationalDerivative_ne_zero _ (reeIntermediateCoordinate_nonconstant n)
  have hs : Ladic.rationalDerivative (LaurentTower.Constants n)
      (reeIntermediateAtlasCoordinate n s false) ≠ 0 := by
    cases s
    · exact hf
    · exact Ladic.rationalDerivative_inverseCoordinate_ne_zero (reeIntermediateCoordinate n) hf
  cases t
  · exact hs
  · rw [reeIntermediateAtlasCoordinate_reciprocal, Ladic.rationalDerivative_inv]
    exact div_ne_zero (neg_ne_zero.mpr hs)
      (pow_ne_zero _ (reeIntermediateAtlasCoordinate_ne_zero n s false))

theorem reeIntermediateAtlasWronskian_ne_zero (n : ℕ) (s t : Bool) :
    Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t) ≠ 0 := by
  intro hz
  apply reeIntermediateAtlasCoordinate_derivative_ne_zero n s t
  rw [Ladic.rationalDerivative_eq_wronskian, hz, map_zero, zero_div]

end Ree.RationalEquationField
