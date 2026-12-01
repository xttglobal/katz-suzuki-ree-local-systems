/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalReeOrbitSumFinitePointLaurent
import Ree.OriginalReeOrbitSumTwoEndpointValues
import Ladic.ValuedLaurentPolynomialPoleBound
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Tower

/-! Exact normal form and degree of the constructed full-Ree invariant.
The simple marked pole gives -X^{-1}; the Weyl endpoint gives the
polynomial degree q^3, with no generation/degree assumption. -/
noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange Polynomial
set_option autoImplicit false

private theorem originalBasePolynomial_eval (n : ℕ) (p : PolynomialBase n) :
    algebraMap (Base n) (embeddedField n)
      (algebraMap (PolynomialBase n) (Base n) p) =
    p.aeval (algebraMap (Base n) (embeddedField n) RatFunc.X) := by
  rw [aeval_algebraMap_apply (embeddedField n), RatFunc.aeval_X_left_eq_algebraMap]

private theorem originalBaseX_inverse (n : ℕ) :
    (algebraMap (Base n) (embeddedField n) RatFunc.X)⁻¹ = originalTameOrbitTerm n := by
  change (algebraMap (Base n) (embeddedField n) RatFunc.X)⁻¹ = pole n ^ (q n - 1)
  rw [quotient_equation]
  exact (map_inv₀ (algebraMap (Base n) (embeddedField n)) RatFunc.X).symm

theorem originalReeOrbitSumBase_simple_pole (n : ℕ) :
    ∃ p : PolynomialBase n, originalReeOrbitSumBase n =
      -RatFunc.X⁻¹ + algebraMap (PolynomialBase n) (Base n) p ∧ p.coeff 0 = 0 := by
  obtain ⟨p, m, hp⟩ := originalReeOrbitSumBase_is_Laurent n
  let w : embeddedField n := algebraMap (Base n) (embeddedField n) RatFunc.X
  have hw0 : w ≠ 0 := (_root_.map_ne_zero (algebraMap (Base n) (embeddedField n))).mpr
    RatFunc.X_ne_zero
  have hw : valuation n w < 1 := by
    apply ((valuation n).val_lt_one_iff hw0).mpr
    rw [originalBaseX_inverse]
    exact originalTameOrbitTerm_value_gt_one n
  have hy : originalReeOrbitSum n = p.aeval w / w ^ m := by
    rw [← originalReeOrbitSumBase_coe, hp, map_div₀, map_pow, originalBasePolynomial_eval]
  have hs : valuation n (originalReeOrbitSum n + w⁻¹) < 1 := by
    rw [originalBaseX_inverse]
    exact originalReeOrbitSum_leading_error n
  obtain ⟨P, hP, hP0⟩ := Ladic.valuedLaurentPolynomial_simple_pole
    (valuation n) w (originalReeOrbitSum n) hw0 hw p m hy hs
  refine ⟨P, ?_, hP0⟩
  apply (algebraMap (Base n) (embeddedField n)).injective
  rw [originalReeOrbitSumBase_coe, map_add, map_neg, map_inv₀,
    originalBasePolynomial_eval]
  exact hP

theorem originalReeOrbitSumBase_polynomial_degree (n : ℕ) (p : PolynomialBase n)
    (hp : originalReeOrbitSumBase n =
      -RatFunc.X⁻¹ + algebraMap (PolynomialBase n) (Base n) p) :
    p.natDegree = q n ^ 3 := by
  let w : embeddedField n := algebraMap (Base n) (embeddedField n) RatFunc.X
  let f := fieldInvolution n
  have hw0 : f w ≠ 0 := (_root_.map_ne_zero f.toRingEquiv.toRingHom).mpr
    ((_root_.map_ne_zero (algebraMap (Base n) (embeddedField n))).mpr RatFunc.X_ne_zero)
  have hi : (f w)⁻¹ = f (originalTameOrbitTerm n) := by
    rw [← map_inv₀, originalBaseX_inverse]
  have hsmall : valuation n (f (originalTameOrbitTerm n)) < 1 := by
    simpa only [matrixFieldAction_weyl] using originalTameOrbitTerm_weyl_small n
  have hw : 1 < valuation n (f w) := by
    apply ((valuation n).one_lt_val_iff hw0).mpr
    rw [hi]
    exact hsmall
  have hτ : 1 < valuation n (originalReeOrbitSum n) := by
    rw [originalReeOrbitSum_value]
    simpa only [originalTameOrbitTerm, map_pow] using originalTameOrbitTerm_value_gt_one n
  have hfixed : f (originalReeOrbitSum n) = originalReeOrbitSum n := by
    have he := originalReeOrbitSum_fixed n ⟨reeWeylGL n, reeWeyl_mem n⟩
    rw [matrixFieldAction_weyl] at he
    exact he
  have hn : originalReeOrbitSum n = -w⁻¹ + p.aeval w := by
    rw [← originalReeOrbitSumBase_coe, hp, map_add, map_neg, map_inv₀,
      originalBasePolynomial_eval]
  have hnF := congrArg f hn
  rw [hfixed, map_add, map_neg, map_inv₀, ← aeval_algHom_apply f] at hnF
  have hev : p.aeval (f w) = originalReeOrbitSum n + (f w)⁻¹ := by
    linear_combination -hnF
  have hval : valuation n (p.aeval (f w)) = valuation n (originalReeOrbitSum n) := by
    rw [hev]
    apply (valuation n).map_add_eq_of_lt_left
    rw [hi]
    exact hsmall.trans hτ
  have hp0 : p ≠ 0 := by
    intro hz
    rw [hz, map_zero, map_zero] at hval
    rw [← hval] at hτ
    exact (not_lt_of_ge zero_le) hτ
  have hpow := originalReeOrbitSum_weyl_endpoint_degree n
  have hτpower := eq_inv_of_mul_eq_one_left hpow
  rw [← inv_pow, ← map_inv₀, ← hi, inv_inv] at hτpower
  have hdegree := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := valuation n) (f w) hw hp0
  exact (pow_right_injective₀ (zero_lt_one.trans hw) hw.ne')
    (hdegree.symm.trans (hval.trans hτpower))

theorem originalReeOrbitSumBase_normal_form (n : ℕ) :
    ∃ p : PolynomialBase n, originalReeOrbitSumBase n =
      -RatFunc.X⁻¹ + algebraMap (PolynomialBase n) (Base n) p ∧
      p.coeff 0 = 0 ∧ p.natDegree = q n ^ 3 := by
  obtain ⟨p, hp, h0⟩ := originalReeOrbitSumBase_simple_pole n
  exact ⟨p, hp, h0, originalReeOrbitSumBase_polynomial_degree n p hp⟩

end Ree.RationalEquationField
