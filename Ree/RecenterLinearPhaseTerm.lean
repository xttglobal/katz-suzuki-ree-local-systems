/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.Parameters
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

/- The linear contribution of the prescribed recentering shift is the
source polar term modulo the strong derivative error. -/
namespace Ree
set_option autoImplicit false
variable {K G : Type*} [Field K]

theorem recenterLinearPhaseTerm_identity (n : ℕ) (s r zeta A : K) (hs : s ≠ 0) :
    A * (-zeta ^ h n / s ^ (h n + 1)) -
      (-zeta ^ (2 * h n - 1) * s ^ h n + zeta ^ (2 * h n - 1) * r ^ h n) =
    -zeta ^ h n * (s ^ (2 * h n) *
      (A / s ^ (3 * h n + 1) - zeta ^ (h n - 1) / s ^ h n * (1 - (r / s) ^ h n))) := by
  have hs1 : s ^ (h n + 1) = s * s ^ h n := by rw [pow_succ]; ring
  have hs2 : s ^ (2 * h n) = (s ^ h n) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm (h n) 2]
  have hs3 : s ^ (3 * h n + 1) = s * (s ^ h n) ^ 3 := by
    rw [pow_succ, show 3 * h n = h n * 3 by omega, pow_mul]
    ring
  have hz2 : zeta ^ (2 * h n - 1) = zeta ^ h n * zeta ^ (h n - 1) := by
    rw [← pow_add]
    congr 1
    have := h_pos n
    omega
  rw [hs1, hs2, hs3, hz2, div_pow]
  field_simp [hs]
  ring

variable [LinearOrderedCommGroupWithZero G]

theorem recenterLinearPhaseTerm_small (v : Valuation K G) (n : ℕ) (s r zeta A : K)
    (hs : s ≠ 0) (hz : v zeta = 1)
    (he : v (s ^ (2 * h n) *
      (A / s ^ (3 * h n + 1) - zeta ^ (h n - 1) / s ^ h n * (1 - (r / s) ^ h n))) < 1) :
    v (A * (-zeta ^ h n / s ^ (h n + 1)) -
      (-zeta ^ (2 * h n - 1) * s ^ h n + zeta ^ (2 * h n - 1) * r ^ h n)) < 1 := by
  rw [recenterLinearPhaseTerm_identity n s r zeta A hs, map_mul, v.map_neg, map_pow,
    hz, one_pow, one_mul]
  exact he

end Ree
