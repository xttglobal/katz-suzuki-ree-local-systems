/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalDerivativeChainRule
import Mathlib.Algebra.Polynomial.Reverse

/-! The order at zero becomes minus the degree at infinity under the
coordinate inversion. This connects local polynomial lengths to the
rational infinity valuation. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

theorem rational_intDegree_pow (f : RatFunc K) (hf : f ≠ 0) (n : ℕ) :
    (f^n).intDegree = n * f.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

theorem rationalInversion_polynomial_intDegree
    (ρ : RatFunc K →ₐ[K] RatFunc K) (hx : ρ RatFunc.X = RatFunc.X⁻¹)
    (P : K[X]) (hP : P ≠ 0) :
    (ρ (algebraMap K[X] (RatFunc K) P)).intDegree = -(P.rootMultiplicity 0 : ℤ) := by
  have he : (aeval (RatFunc.X⁻¹ : RatFunc K) : K[X] →ₐ[K] RatFunc K) =
      ρ.comp (IsScalarTower.toAlgHom K K[X] (RatFunc K)) := by
    apply Polynomial.algHom_ext
    simpa using hx.symm
  have hX : (aeval (RatFunc.X : RatFunc K) : K[X] →ₐ[K] RatFunc K) =
      IsScalarTower.toAlgHom K K[X] (RatFunc K) := by
    apply Polynomial.algHom_ext
    simp
  have hr : ρ (algebraMap K[X] (RatFunc K) P) =
      algebraMap K[X] (RatFunc K) P.reverse / RatFunc.X^P.natDegree := by
    letI : Invertible (RatFunc.X⁻¹ : RatFunc K) := invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
    have hh := eval₂_reverse_mul_pow (algebraMap K (RatFunc K)) (RatFunc.X⁻¹ : RatFunc K) P
    simp only [invOf_eq_inv, inv_inv, ← aeval_def, he, hX,
      AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, inv_pow] at hh
    simpa only [div_eq_mul_inv] using hh.symm
  rw [hr, RatFunc.intDegree_div
    (RatFunc.algebraMap_ne_zero (mt reverse_eq_zero.mp hP))
    (pow_ne_zero _ RatFunc.X_ne_zero), RatFunc.intDegree_polynomial,
    rational_intDegree_pow _ RatFunc.X_ne_zero, RatFunc.intDegree_X,
    rootMultiplicity_eq_natTrailingDegree']
  have hd := P.natDegree_eq_reverse_natDegree_add_natTrailingDegree
  push_cast [hd]
  ring

theorem rationalInversion_intDegree
    (ρ : RatFunc K →ₐ[K] RatFunc K) (hx : ρ RatFunc.X = RatFunc.X⁻¹)
    (f : RatFunc K) (hf : f ≠ 0) :
    (ρ f).intDegree = (f.denom.rootMultiplicity 0 : ℤ) - (f.num.rootMultiplicity 0 : ℤ) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, RatFunc.intDegree_div
    ((_root_.map_ne_zero ρ).mpr (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hf)))
    ((_root_.map_ne_zero ρ).mpr (RatFunc.algebraMap_ne_zero f.denom_ne_zero)),
    rationalInversion_polynomial_intDegree ρ hx _ (RatFunc.num_ne_zero hf),
    rationalInversion_polynomial_intDegree ρ hx _ f.denom_ne_zero]
  ring

theorem rationalInversion_derivative_intDegree
    (ρ : RatFunc K →ₐ[K] RatFunc K) (hx : ρ RatFunc.X = RatFunc.X⁻¹)
    (f : RatFunc K) (hq : f.denom.eval 0 ≠ 0) (hw : rationalWronskian f ≠ 0) :
    (ρ (rationalDerivative K f)).intDegree = -((rationalWronskian f).rootMultiplicity 0 : ℤ) := by
  rw [rationalDerivative_eq_wronskian f, map_div₀, map_pow,
    RatFunc.intDegree_div
      ((_root_.map_ne_zero ρ).mpr (RatFunc.algebraMap_ne_zero hw))
      (pow_ne_zero _ ((_root_.map_ne_zero ρ).mpr (RatFunc.algebraMap_ne_zero f.denom_ne_zero))),
    rationalInversion_polynomial_intDegree ρ hx _ hw,
    rational_intDegree_pow _ ((_root_.map_ne_zero ρ).mpr
      (RatFunc.algebraMap_ne_zero f.denom_ne_zero)),
    rationalInversion_polynomial_intDegree ρ hx _ f.denom_ne_zero]
  have hz : f.denom.rootMultiplicity 0 = 0 := rootMultiplicity_eq_zero hq
  simp [hz]

end Ladic
