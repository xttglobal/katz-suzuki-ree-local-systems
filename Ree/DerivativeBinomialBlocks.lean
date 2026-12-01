/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseBinomialBlocks
import Ree.ClusterPhaseExponents
import Mathlib.Tactic

/- Exact Frobenius blocks and cluster powers for the derivative of the
original Ree phase. -/
namespace Ree
set_option autoImplicit false
variable {K : Type*} [CommRing K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem derivative_D_binomial_block (n : ℕ) (t : K) :
    (1 + t) ^ (D n - 1) = (1 + t ^ q n) ^ (q n - 1) := by
  have hf : (1 + t) ^ q n = 1 + t ^ q n := by
    simp only [q, add_pow_char_pow, one_pow]
  rw [D_sub_one, Nat.add_sub_cancel, pow_mul, hf]

theorem derivative_m_binomial_block (n : ℕ) (t : K) :
    (1 + t) ^ (m n - 1) = (1 + t) * (1 + t ^ (3 * h n)) ^ (q n - h n - 1) := by
  rw [m_cubic_block_exponent, show 3 * h n * (q n - h n - 1) + 2 - 1 =
      3 * h n * (q n - h n - 1) + 1 by omega,
    pow_succ', pow_mul, one_add_pow_three_h]

theorem derivative_l_binomial_block (n : ℕ) (t : K) :
    (1 + t) ^ (l n - 1) = (1 + t ^ h n) ^ (2 * q n - 3 * h n - 1) := by
  have hf : (1 + t) ^ h n = 1 + t ^ h n := by
    simp only [h, add_pow_char_pow, one_pow]
  rw [l_sub_one, Nat.add_sub_cancel, pow_mul, hf]

theorem derivative_e_binomial_block (n : ℕ) (t : K) :
    (1 + t) ^ (e n - 1) = (1 + t ^ (3 * h n)) ^ (h n - 1) := by
  rw [e_eq_three_h_mul, Nat.add_sub_cancel, pow_mul, one_add_pow_three_h]

theorem derivative_cluster_pow_D_sub_one (n : ℕ) (zeta : K)
    (hz : zeta ^ (q n - 1) = -1) : zeta ^ (D n - 1) = -1 := by
  rw [D_sub_one, Nat.add_sub_cancel, Nat.mul_comm (q n) (q n - 1), pow_mul, hz,
    (odd_q n).neg_one_pow]

theorem derivative_cluster_pow_m_sub_one (n : ℕ) (zeta : K)
    (hz : zeta ^ (q n - 1) = -1) : zeta ^ (m n - 1) = 1 := by
  rw [m_sub_one, Nat.add_sub_cancel, Nat.mul_comm (3 * h n - 1) (q n - 1),
    pow_mul, hz, (even_three_h_sub_one n).neg_one_pow]

theorem derivative_cluster_pow_l_sub_one (n : ℕ) (zeta : K)
    (hz : zeta ^ (q n - 1) = -1) : zeta ^ (l n - 1) = -zeta ^ (h n - 1) := by
  have he : l n - 1 = (h n - 1) + (q n - 1) * (2 * h n - 1) := by
    rw [l_eq_h_add]
    have := h_pos n
    omega
  rw [he, pow_add, pow_mul, hz, (odd_two_h_sub_one n).neg_one_pow]
  ring

end Ree
