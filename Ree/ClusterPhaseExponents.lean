/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.Parameters
import Mathlib.Tactic

/- Source cluster powers for the phase exponents. -/
namespace Ree
set_option autoImplicit false
variable {K : Type*} [CommRing K]

theorem clusterPhase_pow_D (n : ℕ) (zeta : K)
    (hz : zeta ^ (q n - 1) = -1) : zeta ^ D n = -zeta := by
  rw [D_sub_one, pow_succ', Nat.mul_comm (q n) (q n - 1), pow_mul, hz,
    (odd_q n).neg_pow, one_pow]
  ring

theorem clusterPhase_pow_m (n : ℕ) (zeta : K)
    (hz : zeta ^ (q n - 1) = -1) : zeta ^ m n = zeta := by
  rw [m_sub_one, pow_succ', Nat.mul_comm (3 * h n - 1) (q n - 1), pow_mul, hz,
    (even_three_h_sub_one n).neg_one_pow]
  ring

theorem clusterPhase_pow_l (n : ℕ) (zeta : K)
    (hz : zeta ^ (q n - 1) = -1) : zeta ^ l n = -zeta ^ h n := by
  rw [l_eq_h_add, pow_add, pow_mul, hz, (odd_two_h_sub_one n).neg_pow, one_pow]
  ring

end Ree
