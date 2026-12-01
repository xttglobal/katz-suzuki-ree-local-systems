/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalWronskian
public import Mathlib.FieldTheory.RatFunc.Valuation

/-! The differential coefficient in the parameter 1/X at infinity. The
target chart is chosen by whether the rational function has a pole. Its
infinity valuation supplies the missing multiplicity in the degree 2d-2
differential count. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
open scoped Classical

theorem rationalDerivative_inv {K : Type*} [Field K] (f : RatFunc K) :
    rationalDerivative K f⁻¹ = -(rationalDerivative K f) / f^2 := by
  rw [(rationalDerivative K).leibniz_inv, smul_eq_mul]
  simp only [div_eq_mul_inv, inv_pow]
  ring

theorem rational_D_inv_eq_wronskian {K : Type*} [Field K] (f : RatFunc K) (hf : f ≠ 0) :
    KaehlerDifferential.D K (RatFunc K) f⁻¹ =
      (-algebraMap K[X] (RatFunc K) (rationalWronskian f) /
        (algebraMap K[X] (RatFunc K) f.num)^2) •
          KaehlerDifferential.D K (RatFunc K) RatFunc.X := by
  apply (rationalDifferentialEquiv K).injective
  rw [map_smul, rationalDifferentialEquiv_D_X, smul_eq_mul, mul_one]
  change rationalDerivative K f⁻¹ = _
  rw [rationalDerivative_inv, rationalDerivative_eq_wronskian]
  conv_lhs => arg 2; rw [← RatFunc.num_div_denom f]
  have hp := RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hf)
  have hq := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  field_simp [hp, hq]

theorem rational_D_in_inverse_parameter {K : Type*} [Field K] (f : RatFunc K) :
    KaehlerDifferential.D K (RatFunc K) f =
      (-(RatFunc.X : RatFunc K)^2 * rationalDerivative K f) •
        KaehlerDifferential.D K (RatFunc K) RatFunc.X⁻¹ := by
  apply (rationalDifferentialEquiv K).injective
  rw [map_smul]
  change rationalDerivative K f =
    (-(RatFunc.X : RatFunc K)^2 * rationalDerivative K f) * rationalDerivative K RatFunc.X⁻¹
  rw [rationalDerivative_inv, show rationalDerivative K (RatFunc.X : RatFunc K) = 1 from
    rationalDifferentialEquiv_D_X K]
  field_simp [RatFunc.X_ne_zero]

def rationalInfinityTarget {K : Type*} [Field K] (f : RatFunc K) : RatFunc K :=
  if f.num.natDegree ≤ f.denom.natDegree then f else f⁻¹

def rationalInfinityJacobian {K : Type*} [Field K] (f : RatFunc K) : RatFunc K :=
  -(RatFunc.X : RatFunc K)^2 * rationalDerivative K (rationalInfinityTarget f)

theorem rationalInfinityJacobian_differential {K : Type*} [Field K] (f : RatFunc K) :
    KaehlerDifferential.D K (RatFunc K) (rationalInfinityTarget f) =
      rationalInfinityJacobian f • KaehlerDifferential.D K (RatFunc K) RatFunc.X⁻¹ :=
  rational_D_in_inverse_parameter (rationalInfinityTarget f)

theorem rationalDerivative_intDegree {K : Type*} [Field K] (f : RatFunc K)
    (hw : rationalWronskian f ≠ 0) :
    (rationalDerivative K f).intDegree =
      ((rationalWronskian f).natDegree : ℤ) - 2*(f.denom.natDegree : ℤ) := by
  have hQ := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  rw [rationalDerivative_eq_wronskian, RatFunc.intDegree_div
    (RatFunc.algebraMap_ne_zero hw) (pow_ne_zero _ hQ), pow_two,
    RatFunc.intDegree_mul hQ hQ, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  ring

theorem rationalInfinityJacobian_ne_zero {K : Type*} [Field K] (f : RatFunc K)
    (hf : f ≠ 0) (hD : rationalDerivative K f ≠ 0) : rationalInfinityJacobian f ≠ 0 := by
  apply mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ RatFunc.X_ne_zero))
  unfold rationalInfinityTarget
  split
  · exact hD
  · rw [rationalDerivative_inv]
    exact div_ne_zero (neg_ne_zero.mpr hD) (pow_ne_zero _ hf)

theorem rationalInfinityJacobian_intDegree {K : Type*} [Field K] (f : RatFunc K)
    (hf : f ≠ 0) (hw : rationalWronskian f ≠ 0) :
    (rationalInfinityJacobian f).intDegree =
      ((rationalWronskian f).natDegree : ℤ) + 2 -
        2*(max f.num.natDegree f.denom.natDegree : ℕ) := by
  have hD : rationalDerivative K f ≠ 0 := by
    rw [rationalDerivative_eq_wronskian]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero hw)
      (pow_ne_zero _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero))
  have hX : (-(RatFunc.X : RatFunc K)^2).intDegree = 2 := by
    rw [RatFunc.intDegree_neg, pow_two, RatFunc.intDegree_mul RatFunc.X_ne_zero RatFunc.X_ne_zero,
      RatFunc.intDegree_X]
    norm_num
  unfold rationalInfinityJacobian rationalInfinityTarget
  split_ifs with h
  · rw [RatFunc.intDegree_mul (neg_ne_zero.mpr (pow_ne_zero _ RatFunc.X_ne_zero)) hD,
      hX, rationalDerivative_intDegree f hw, max_eq_right h]
    ring
  · have hi : -(rationalDerivative K f) / f^2 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hD) (pow_ne_zero _ hf)
    rw [rationalDerivative_inv,
      RatFunc.intDegree_mul (neg_ne_zero.mpr (pow_ne_zero _ RatFunc.X_ne_zero)) hi,
      hX, RatFunc.intDegree_div (neg_ne_zero.mpr hD) (pow_ne_zero _ hf),
      RatFunc.intDegree_neg, rationalDerivative_intDegree f hw, pow_two,
      RatFunc.intDegree_mul hf hf, RatFunc.intDegree, max_eq_left (by omega : f.denom.natDegree ≤ f.num.natDegree)]
    ring

theorem rationalInfinityJacobian_valuation {K : Type*} [Field K] (f : RatFunc K)
    (hf : f ≠ 0) (hw : rationalWronskian f ≠ 0) :
    RatFunc.inftyValuation K (rationalInfinityJacobian f) =
      WithZero.exp (((rationalWronskian f).natDegree : ℤ) + 2 -
        2*(max f.num.natDegree f.denom.natDegree : ℕ)) := by
  have hD : rationalDerivative K f ≠ 0 := by
    rw [rationalDerivative_eq_wronskian]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero hw)
      (pow_ne_zero _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero))
  rw [RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_nonzero K (rationalInfinityJacobian_ne_zero f hf hD),
    rationalInfinityJacobian_intDegree f hf hw]

end Ladic
