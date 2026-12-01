/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseDerivative
import Ree.PhaseMonomialShiftBounds
import Mathlib.Tactic

/- Exact assembly of all recentering remainders around the original
phase, including the derivative and quadratic coefficient. -/
namespace Ree
open Polynomial
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3]

theorem phaseQuadraticShift_difference {n : ℕ} (hn : 1 ≤ n) (s w d : K) :
    (descentPhase n s).eval (w + d) - (descentPhase n s).eval w -
      (descentPhase n s).derivative.eval w * d + s ^ (3 * h n + 2) * w ^ (m n - 2) * d ^ 2 =
    s ^ a n * ((w + d) ^ D n - w ^ (D n - 1) * (w + d)) -
      s ^ (3 * h n + 2) * ((w + d) ^ m n - w ^ (m n - 2) * (w + d) ^ 2) -
      s ^ (2 * h n + 1) * ((w + d) ^ l n - w ^ (l n - 1) * (w + d)) -
      s * ((w + d) ^ e n - w ^ (e n - 1) * (w + d)) := by
  have hD : w ^ (D n - 1) * w = w ^ D n := by
    rw [← pow_succ]
    congr 1
    have := D_sub_one n
    omega
  have hm2 : w ^ (m n - 2) * w ^ 2 = w ^ m n := by
    rw [← pow_add]
    congr 1
    have := m_cubic_block_exponent n
    omega
  have hm1 : w ^ (m n - 2) * w = w ^ (m n - 1) := by
    rw [← pow_succ]
    congr 1
    have := m_cubic_block_exponent n
    omega
  have hl : w ^ (l n - 1) * w = w ^ l n := by
    rw [← pow_succ]
    congr 1
    have := l_sub_one n
    omega
  have he : w ^ (e n - 1) * w = w ^ e n := by
    rw [← pow_succ, Nat.sub_add_cancel (e_pos n)]
  rw [derivative_descentPhase hn]
  simp only [descentPhase, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  rw [← hD, ← hm2, ← hm1, ← hl, ← he, pow_two (w + d), pow_two w]
  linear_combination -s ^ (3 * h n + 2) * w ^ (m n - 2) * w * d * (two_eq_neg_one (k := K))

end Ree
