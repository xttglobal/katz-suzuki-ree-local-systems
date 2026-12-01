/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseDerivative
import Ree.DerivativeBinomialBlocks
import Mathlib.Tactic

/- Exact normalized evaluation of the original derivative at a first
chart point. -/
noncomputable section
namespace Ree
open Polynomial
set_option autoImplicit false
variable {K : Type*} [Field K] [CharP K 3]

def firstDerivativeNormalized (n : ℕ) (s zeta t : K) : K :=
  s ^ q n * (1 - (1 + t ^ q n) ^ (q n - 1)) +
    s * (1 + t) * (1 + t ^ (3 * h n)) ^ (q n - h n - 1) +
    zeta ^ (h n - 1) / s ^ h n * (1 + t ^ h n) ^ (2 * q n - 3 * h n - 1) -
    zeta ^ (e n - 1) / s ^ (3 * h n) * (1 + t ^ (3 * h n)) ^ (h n - 1)

theorem firstDerivativeNormalized_formula {n : ℕ} (hn : 1 ≤ n)
    (s zeta t : K) (hs : s ≠ 0) (hz : zeta ^ (q n - 1) = -1) :
    (descentPhase n s).derivative.eval (zeta * (1 + t)) / s ^ (3 * h n + 1) =
      firstDerivativeNormalized n s zeta t := by
  have hd : s ^ a n / s ^ (3 * h n + 1) = s ^ q n := by
    rw [a, show q n + 3 * h n + 1 = q n + (3 * h n + 1) by omega, pow_add]
    field_simp [hs]
  have hm : s ^ (3 * h n + 2) / s ^ (3 * h n + 1) = s := by
    rw [show 3 * h n + 2 = (3 * h n + 1) + 1 by omega, pow_succ]
    field_simp [hs]
  have hl : s ^ (2 * h n + 1) / s ^ (3 * h n + 1) = 1 / s ^ h n := by
    rw [show 3 * h n + 1 = (2 * h n + 1) + h n by omega, pow_add]
    field_simp [hs] <;> simp only [pow_add, pow_one] <;> ring
  have he : s / s ^ (3 * h n + 1) = 1 / s ^ (3 * h n) := by
    rw [pow_succ]
    field_simp [hs]
  rw [derivative_descentPhase hn]
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, mul_pow, eval_one]
  rw [derivative_cluster_pow_D_sub_one n zeta hz, derivative_cluster_pow_m_sub_one n zeta hz,
    derivative_cluster_pow_l_sub_one n zeta hz, derivative_D_binomial_block,
    derivative_m_binomial_block, derivative_l_binomial_block, derivative_e_binomial_block]
  simp only [add_div, sub_div, mul_div_right_comm, neg_one_mul, one_mul]
  rw [hd, hm, hl, he]
  dsimp only [firstDerivativeNormalized]
  ring

end Ree
