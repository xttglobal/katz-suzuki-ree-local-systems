/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalInfinityDifferential
public import Ladic.RationalInversionCharts

/-! Chain rule for the rational Kähler derivative. In particular, changing
to the inverse source coordinate preserves a nonzero differential. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

theorem rationalDerivative_comp (ρ : RatFunc K →ₐ[K] RatFunc K) (f : RatFunc K) :
    rationalDerivative K (ρ f) =
      ρ (rationalDerivative K f) * rationalDerivative K (ρ RatFunc.X) := by
  have hx : (aeval (RatFunc.X : RatFunc K) : K[X] →ₐ[K] RatFunc K) =
      IsScalarTower.toAlgHom K K[X] (RatFunc K) := by
    apply Polynomial.algHom_ext
    simp only [aeval_X, IsScalarTower.toAlgHom_apply, RatFunc.algebraMap_X]
  have he (P : K[X]) : aeval (ρ RatFunc.X) P = ρ (algebraMap K[X] (RatFunc K) P) := by
    rw [aeval_algHom_apply, hx]
    rfl
  have hd (P : K[X]) : rationalDerivative K (ρ (algebraMap K[X] (RatFunc K) P)) =
      ρ (algebraMap K[X] (RatFunc K) P.derivative) * rationalDerivative K (ρ RatFunc.X) := by
    rw [← he, (rationalDerivative K).map_aeval, he, smul_eq_mul]
  conv_lhs => arg 2; rw [← RatFunc.num_div_denom f]
  rw [map_div₀, (rationalDerivative K).leibniz_div, hd, hd,
    rationalDerivative_eq_wronskian f]
  simp only [rationalWronskian, wronskian, map_div₀, map_inv₀, map_pow, map_sub, map_mul,
    smul_eq_mul, div_eq_mul_inv, inv_pow]
  ring

theorem rationalDerivative_inverseCoordinate (f : RatFunc K) :
    rationalDerivative K ((RationalInversion.coordinateInversion K).symm f) =
      (RationalInversion.coordinateInversion K).symm
        (-(RatFunc.X : RatFunc K)^2 * rationalDerivative K f) := by
  have hc : rationalDerivative K ((RationalInversion.coordinateInversion K).symm f) =
      (RationalInversion.coordinateInversion K).symm (rationalDerivative K f) *
        rationalDerivative K ((RationalInversion.coordinateInversion K).symm RatFunc.X) :=
    rationalDerivative_comp (RationalInversion.coordinateInversion K).symm.toAlgHom f
  rw [hc, RationalInversion.coordinateInversion_symm_X,
    rationalDerivative_inv, show rationalDerivative K (RatFunc.X : RatFunc K) = 1 from
      rationalDifferentialEquiv_D_X K]
  simp only [map_mul, map_neg, map_pow, RationalInversion.coordinateInversion_symm_X,
    div_eq_mul_inv, inv_pow]
  ring

theorem rationalDerivative_inverseCoordinate_ne_zero (f : RatFunc K)
    (hf : rationalDerivative K f ≠ 0) :
    rationalDerivative K ((RationalInversion.coordinateInversion K).symm f) ≠ 0 := by
  rw [rationalDerivative_inverseCoordinate]
  exact (_root_.map_ne_zero _).mpr
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ RatFunc.X_ne_zero)) hf)

end Ladic
