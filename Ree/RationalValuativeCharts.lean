/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalSeparated
public import Ladic.ReciprocalValuationExtension

@[expose] public noncomputable section

namespace Ree.RationalEquationField

theorem baseCoordinates_reciprocal (n : ℕ) :
    algebraMap (PolynomialBase n) (overlapBase n) Polynomial.X *
      algebraMap (infinityBase n) (overlapBase n) (infinityCoordinate n) = 1 := by
  apply Subtype.ext
  change (RatFunc.X : Base n) * (infinityCoordinate n : Base n) = 1
  rw [infinityCoordinate_coe, quotient]
  exact mul_inv_cancel₀ RatFunc.X_ne_zero

variable (n : ℕ) {R K : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem affine_valuative_alternative (α : PolynomialBase n →+* K)
    (β : LaurentTower.Constants n →+* R)
    (hc : α.comp (algebraMap (LaurentTower.Constants n) (PolynomialBase n)) =
      (algebraMap R K).comp β) :
    (∃ a : PolynomialBase n →+* R,
      a.comp (algebraMap (LaurentTower.Constants n) (PolynomialBase n)) = β ∧
      (algebraMap R K).comp a = α) ∨
    (∃ (b : infinityBase n →+* R) (γ : overlapBase n →+* K),
      b.comp (algebraMap (LaurentTower.Constants n) (infinityBase n)) = β ∧
      γ.comp (algebraMap (PolynomialBase n) (overlapBase n)) = α ∧
      γ.comp (algebraMap (infinityBase n) (overlapBase n)) = (algebraMap R K).comp b) := by
  letI : IsLocalization.Away
      ((AlgEquiv.refl : PolynomialBase n ≃ₐ[LaurentTower.Constants n] PolynomialBase n) Polynomial.X)
      (overlapBase n) := Ladic.RationalChartOverlap.overlap_localization (LaurentTower.Constants n)
  exact Ladic.reciprocalCharts_extension
    (AlgEquiv.refl : PolynomialBase n ≃ₐ[LaurentTower.Constants n] PolynomialBase n)
    (Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n))
    (Ladic.RationalChartOverlap.constants_compatible (LaurentTower.Constants n))
    (baseCoordinates_reciprocal n) α β hc

theorem infinity_valuative_alternative (α : infinityBase n →+* K)
    (β : LaurentTower.Constants n →+* R)
    (hc : α.comp (algebraMap (LaurentTower.Constants n) (infinityBase n)) =
      (algebraMap R K).comp β) :
    (∃ b : infinityBase n →+* R,
      b.comp (algebraMap (LaurentTower.Constants n) (infinityBase n)) = β ∧
      (algebraMap R K).comp b = α) ∨
    (∃ (a : PolynomialBase n →+* R) (γ : overlapBase n →+* K),
      a.comp (algebraMap (LaurentTower.Constants n) (PolynomialBase n)) = β ∧
      γ.comp (algebraMap (infinityBase n) (overlapBase n)) = α ∧
      γ.comp (algebraMap (PolynomialBase n) (overlapBase n)) = (algebraMap R K).comp a) := by
  letI : IsLocalization.Away
      ((Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n)) Polynomial.X)
      (overlapBase n) := overlapInverseLocalization n
  apply Ladic.reciprocalCharts_extension
    (Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n))
    (AlgEquiv.refl : PolynomialBase n ≃ₐ[LaurentTower.Constants n] PolynomialBase n)
    (Ladic.RationalChartOverlap.constants_compatible (LaurentTower.Constants n)).symm
    _ α β hc
  change algebraMap (infinityBase n) (overlapBase n) (infinityCoordinate n) *
    algebraMap (PolynomialBase n) (overlapBase n) Polynomial.X = 1
  exact (mul_comm
    (algebraMap (infinityBase n) (overlapBase n) (infinityCoordinate n))
    (algebraMap (PolynomialBase n) (overlapBase n) Polynomial.X)).trans
      (baseCoordinates_reciprocal n)

end Ree.RationalEquationField
