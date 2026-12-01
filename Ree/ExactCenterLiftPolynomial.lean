/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseDerivative
import Mathlib.Tactic

/- The normalized derivative in the source centre coordinate. Its linear
coefficient follows from the second derivative. -/
noncomputable section
namespace Ree
open Polynomial
set_option autoImplicit false
variable {K : Type*} [Field K] [CharP K 3]

def exactCenterLiftPolynomial (n : ℕ) (s zeta c0 : K) : K[X] :=
  C (1 / s ^ (3 * h n + 1)) *
    (descentPhase n s).derivative.comp (C (zeta / s) * X + C c0)

theorem exactCenterLiftPolynomial_eval (n : ℕ) (s zeta c0 x : K) :
    (exactCenterLiftPolynomial n s zeta c0).eval x =
      (descentPhase n s).derivative.eval (c0 + zeta * x / s) / s ^ (3 * h n + 1) := by
  have hc : zeta / s * x + c0 = c0 + zeta * x / s := by ring
  simp only [exactCenterLiftPolynomial, eval_mul, eval_C, eval_comp, eval_add, eval_X, hc]
  ring

theorem exactCenterLiftPolynomial_coeff_zero (n : ℕ) (s zeta c0 : K) :
    (exactCenterLiftPolynomial n s zeta c0).coeff 0 =
      (descentPhase n s).derivative.eval c0 / s ^ (3 * h n + 1) := by
  rw [coeff_zero_eq_eval_zero, exactCenterLiftPolynomial_eval]
  simp

theorem exactCenterLiftPolynomial_coeff_one {n : ℕ} (hn : 1 ≤ n)
    (s zeta c0 : K) (hs : s ≠ 0) :
    (exactCenterLiftPolynomial n s zeta c0).coeff 1 = zeta * c0 ^ (m n - 2) := by
  have hc : (exactCenterLiftPolynomial n s zeta c0).derivative.eval 0 =
      (exactCenterLiftPolynomial n s zeta c0).coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [← hc, exactCenterLiftPolynomial, derivative_C_mul, derivative_comp,
    derivative_two_descentPhase hn]
  simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero,
    eval_mul, eval_C, eval_comp, eval_add, eval_X, mul_zero, zero_add, eval_pow]
  rw [show 3 * h n + 2 = (3 * h n + 1) + 1 by omega, pow_succ]
  field_simp [hs]
  simp only [pow_add, pow_one]
  ring

end Ree
