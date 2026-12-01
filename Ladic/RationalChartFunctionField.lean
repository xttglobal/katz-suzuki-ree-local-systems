/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartKaehler

/-! The rational chart map has the specified pullback on function fields. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

def rationalChartToFunctionField (Q : K[X]) (hQ : Q ≠ 0) :
    rationalChartRing Q →+* RatFunc K :=
  IsLocalization.Away.lift Q (RatFunc.algebraMap_ne_zero hQ).isUnit

theorem rationalChartToFunctionField_polynomial (Q : K[X]) (hQ : Q ≠ 0) (p : K[X]) :
    rationalChartToFunctionField Q hQ (rationalChartPolynomialMap Q p) =
      algebraMap K[X] (RatFunc K) p :=
  IsLocalization.Away.lift_eq _ _ _

theorem rationalChartToFunctionField_inverse (Q : K[X]) (hQ : Q ≠ 0) :
    rationalChartToFunctionField Q hQ (rationalChartInverse Q) =
      (algebraMap K[X] (RatFunc K) Q)⁻¹ := by
  apply mul_left_cancel₀ (RatFunc.algebraMap_ne_zero hQ)
  rw [mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero hQ),
    ← rationalChartToFunctionField_polynomial Q hQ Q, ← map_mul,
    rationalChart_inverse, map_one]

theorem rationalChartToFunctionField_coordinate (P Q : K[X]) (hQ : Q ≠ 0) :
    rationalChartToFunctionField Q hQ (rationalChartCoordinate P Q) =
      algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := by
  rw [rationalChartCoordinate, map_mul, rationalChartToFunctionField_polynomial,
    rationalChartToFunctionField_inverse, div_eq_mul_inv]

theorem rationalChartToFunctionField_num_denom (f : RatFunc K) :
    rationalChartToFunctionField f.denom f.denom_ne_zero
      (rationalChartCoordinate f.num f.denom) = f := by
  rw [rationalChartToFunctionField_coordinate, RatFunc.num_div_denom]

end Ladic
