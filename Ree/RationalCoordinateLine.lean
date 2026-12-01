/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalConstantField
public import Ree.GrossBorelAffineCoordinates
public import Mathlib.Algebra.Polynomial.Derivative

/-! The R coordinate generates a rational function field over the
geometric constants and embeds its polynomial ring in the complementary
normalization. The polynomial quotient derivative is computed explicitly. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem coordinateR_value_gt_one (n : ℕ) : 1 < valuation n (coordinates n).R :=
  (LaurentTower.R_value n).1

theorem coordinateR_ne_zero (n : ℕ) : (coordinates n).R ≠ 0 := by
  intro he
  have h := coordinateR_value_gt_one n
  rw [he, map_zero] at h
  exact (not_lt_of_ge zero_le) h

theorem coordinateR_transcendental (n : ℕ) :
    Transcendental (LaurentTower.Constants n) (coordinates n).R :=
  Valuation.transcendental_of_ne_one (LaurentTower.Constants n)
    (v := valuation n) (coordinates n).R (coordinateR_ne_zero n)
    (coordinateR_value_gt_one n).ne'

def coordinateRField (n : ℕ) :
    IntermediateField (LaurentTower.Constants n) (embeddedField n) :=
  IntermediateField.adjoin (LaurentTower.Constants n) {(coordinates n).R}

def coordinateRFieldEquiv (n : ℕ) :
    RatFunc (LaurentTower.Constants n) ≃ₐ[LaurentTower.Constants n] coordinateRField n :=
  RatFunc.algEquivOfTranscendental (coordinates n).R (coordinateR_transcendental n)

theorem coordinateRFieldEquiv_X (n : ℕ) :
    ((coordinateRFieldEquiv n RatFunc.X : coordinateRField n) : embeddedField n) =
      (coordinates n).R := by
  exact RatFunc.algEquivOfTranscendental_X (coordinates n).R (coordinateR_transcendental n)

def coordinateRPolynomialMap (n : ℕ) :
    (LaurentTower.Constants n)[X] →ₐ[LaurentTower.Constants n] infinityNormalization n :=
  aeval (infinityR n)

theorem coordinateRPolynomialMap_injective (n : ℕ) :
    Function.Injective (coordinateRPolynomialMap n) := by
  intro f g he
  apply (transcendental_iff_injective.mp (coordinateR_transcendental n))
  have h := congrArg (fun x : infinityNormalization n => (x : embeddedField n)) he
  let e : infinityNormalization n →ₐ[LaurentTower.Constants n] embeddedField n :=
    (infinityNormalization n).val.restrictScalars (LaurentTower.Constants n)
  change e (aeval (infinityR n) f) = e (aeval (infinityR n) g) at h
  have hR : e (infinityR n) = (coordinates n).R := rfl
  rw [← aeval_algHom_apply, ← aeval_algHom_apply, hR] at h
  exact h

def coordinateRQuotientPolynomial (n : ℕ) : (LaurentTower.Constants n)[X] :=
  (X ^ q n - X) ^ (q n - 1)

theorem coordinateRPolynomialMap_quotient (n : ℕ) :
    coordinateRPolynomialMap n (coordinateRQuotientPolynomial n) = infinityParameter n := by
  rw [infinityParameter_eq]
  simp [coordinateRPolynomialMap, coordinateRQuotientPolynomial]

theorem coordinateRQuotientPolynomial_derivative (n : ℕ) :
    derivative (coordinateRQuotientPolynomial n) =
      (X ^ q n - X) ^ (q n - 2) := by
  have hq : (q n : LaurentTower.Constants n) = 0 := by
    rw [q_eq, Nat.cast_mul, Nat.cast_pow]
    simp only [CharP.cast_eq_zero, zero_mul]
  have hqm : ((q n - 1 : ℕ) : LaurentTower.Constants n) = -1 := by
    rw [Nat.cast_sub (Nat.le_of_lt (q_gt_one n)), hq, Nat.cast_one, zero_sub]
  rw [coordinateRQuotientPolynomial, derivative_pow, derivative_sub,
    derivative_X_pow, hq, C_0, zero_mul, derivative_X, zero_sub, hqm]
  rw [show q n - 1 - 1 = q n - 2 by omega]
  simp

theorem coordinateRQuotientPolynomial_derivative_in_normalization (n : ℕ) :
    coordinateRPolynomialMap n (derivative (coordinateRQuotientPolynomial n)) =
      (infinityR n ^ q n - infinityR n) ^ (q n - 2) := by
  rw [coordinateRQuotientPolynomial_derivative]
  simp [coordinateRPolynomialMap]

end Ree.RationalEquationField
