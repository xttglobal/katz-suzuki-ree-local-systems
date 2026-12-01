/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.QuadraticChartCoefficientBounds
import Ree.QuadraticChartLowCoefficients
import Ree.PhaseQuadraticShiftDifference
import Mathlib.Algebra.Polynomial.Roots

/- The complete source phase at an exact centre, after its scalar is
removed and a quadratic scale is chosen, is X² plus a polynomial whose
every coefficient is strictly integral. -/
noncomputable section
namespace Ree
open Polynomial
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero G]

def quadraticChartPhase (n : ℕ) (s c b : K) : K[X] :=
  (descentPhase n s).comp (C c + C b * X) - C ((descentPhase n s).eval c)

theorem quadraticChartPhase_normalized [Infinite K] {n : ℕ} (hn : 1 ≤ n) (s c b : K)
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * b ^ 2 = -1) :
    quadraticChartPhase n s c b = X ^ 2 + quadraticChartRemainder n s c b := by
  apply Polynomial.funext
  intro x
  have hq : s ^ (3 * h n + 2) * c ^ (m n - 2) * (b * x) ^ 2 = -(x ^ 2) := by
    rw [mul_pow, ← mul_assoc, hquad, neg_one_mul]
  have he := phaseQuadraticShift_difference hn s c (b * x)
  rw [hcrit, zero_mul, sub_zero, hq, phase_D_shift_remainder,
    phase_m_shift_remainder, phase_l_shift_remainder, phase_e_shift_remainder] at he
  simp only [quadraticChartPhase, quadraticChartRemainder, quadraticChartBlock,
    eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_comp]
  simp only [← mul_pow]
  linear_combination he

theorem quadraticChartPhase_error_coeff_small [Infinite K]
    (v : Valuation K G) {n : ℕ} (hn : 1 ≤ n) (s c b : K)
    (hs : 1 < v s) (hc : v c = 1)
    (hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2))
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * b ^ 2 = -1) (i : ℕ) :
    v ((quadraticChartPhase n s c b - X ^ 2).coeff i) < 1 := by
  rw [quadraticChartPhase_normalized hn s c b hcrit hquad, add_sub_cancel_left]
  exact quadraticChartRemainder_coeff_small v hn s c b hs hc hb i

theorem quadraticChartPhase_low_coefficients [Infinite K]
    {n : ℕ} (hn : 1 ≤ n) (s c b : K)
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * b ^ 2 = -1) :
    (quadraticChartPhase n s c b).coeff 0 = 0 ∧
      (quadraticChartPhase n s c b).coeff 1 = 0 ∧
      (quadraticChartPhase n s c b).coeff 2 = 1 := by
  rw [quadraticChartPhase_normalized hn s c b hcrit hquad]
  simp only [coeff_add, coeff_X_pow, quadraticChartRemainder_coeff_zero hn s c b 0 (by decide),
    quadraticChartRemainder_coeff_zero hn s c b 1 (by decide),
    quadraticChartRemainder_coeff_zero hn s c b 2 (by decide)]
  simp

end Ree
