/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationPolynomialUnitGaussCompletion

/-! Constant-one and coordinate norms in the completed unit Gauss
polynomial ring, before any physical-field specialization. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false
variable {K : Type} [Field K] (v : Valuation K NNReal)

theorem unitGaussCoordinateNorm_one : ‖(1 : unitGaussCompletion v)‖ = 1 := by
  calc
    ‖(1 : unitGaussCompletion v)‖ =
        ‖polynomialUnitGaussEmbedding v (C (1 : K))‖ := by rw [C_1, map_one]
    _ = (C (1 : K)).gaussNorm (valuationRealAbsoluteValue v) 1 :=
      polynomialUnitGaussEmbedding_norm v _
    _ = 1 := by
      rw [gaussNorm_C]
      change (v (1 : K) : ℝ) = 1
      simp only [map_one, NNReal.coe_one]

theorem unitGaussCoordinateNorm_X :
    ‖polynomialUnitGaussEmbedding v (X : K[X])‖ = 1 := by
  rw [polynomialUnitGaussEmbedding_norm, ← Polynomial.monomial_one_one_eq_X,
    Polynomial.gaussNorm_monomial]
  simp only [map_one, one_pow, one_mul]

end Ladic
