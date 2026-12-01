/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.DerivativeBinomialBlocks
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

/- The recentering quadratic coefficient is the source polar coefficient
times its integral Frobenius block. -/
namespace Ree
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3]

theorem recenterQuadraticPhaseTerm_identity (n : ℕ) (s zeta t : K)
    (hs : s ≠ 0) (hz : zeta ^ (q n - 1) = -1) :
    s ^ (3 * h n + 2) * (zeta * (1 + t)) ^ (m n - 2) *
      (-zeta ^ h n / s ^ (h n + 1)) ^ 2 =
    zeta ^ (2 * h n - 1) * s ^ h n * (1 + t ^ (3 * h n)) ^ (q n - h n - 1) := by
  have hzs : (-zeta ^ h n) ^ 2 = zeta ^ (2 * h n) := by
    rw [neg_sq, ← pow_mul, Nat.mul_comm (h n) 2]
  have hsc : s ^ (3 * h n + 2) / (s ^ (h n + 1)) ^ 2 = s ^ h n := by
    rw [show 3 * h n + 2 = h n + (h n + 1) * 2 by omega, pow_add, pow_mul]
    field_simp [hs]
  have hzc : zeta ^ (m n - 2) * zeta ^ (2 * h n) = zeta ^ (2 * h n - 1) := by
    have he : (m n - 2) + 2 * h n = (m n - 1) + (2 * h n - 1) := by
      have := m_cubic_block_exponent n
      have := h_pos n
      omega
    rw [← pow_add, he, pow_add, derivative_cluster_pow_m_sub_one n zeta hz, one_mul]
  have htc : (1 + t) ^ (m n - 2) = (1 + t ^ (3 * h n)) ^ (q n - h n - 1) := by
    rw [m_cubic_block_exponent, Nat.add_sub_cancel, pow_mul, one_add_pow_three_h]
  calc
    _ = (s ^ (3 * h n + 2) / (s ^ (h n + 1)) ^ 2) *
        (zeta ^ (m n - 2) * zeta ^ (2 * h n)) * (1 + t) ^ (m n - 2) := by
      rw [mul_pow, div_pow, hzs]
      ring
    _ = _ := by rw [hsc, hzc, htc]; ring

variable [LinearOrderedCommGroupWithZero G]

theorem recenterQuadraticPhaseTerm_small (v : Valuation K G) (n : ℕ) (s zeta t : K)
    (hs : s ≠ 0) (hz : zeta ^ (q n - 1) = -1) (hzval : v zeta = 1)
    (he : v (s ^ h n * ((1 + t ^ (3 * h n)) ^ (q n - h n - 1) - 1)) < 1) :
    v (s ^ (3 * h n + 2) * (zeta * (1 + t)) ^ (m n - 2) *
      (-zeta ^ h n / s ^ (h n + 1)) ^ 2 - zeta ^ (2 * h n - 1) * s ^ h n) < 1 := by
  have hformula := recenterQuadraticPhaseTerm_identity n s zeta t hs hz
  have herr : s ^ (3 * h n + 2) * (zeta * (1 + t)) ^ (m n - 2) *
      (-zeta ^ h n / s ^ (h n + 1)) ^ 2 - zeta ^ (2 * h n - 1) * s ^ h n =
      zeta ^ (2 * h n - 1) * (s ^ h n * ((1 + t ^ (3 * h n)) ^ (q n - h n - 1) - 1)) := by
    rw [hformula]
    ring
  rw [herr, map_mul, map_pow, hzval, one_pow, one_mul]
  exact he

end Ree
