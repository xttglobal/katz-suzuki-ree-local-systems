/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseTailStrictThresholds
import Mathlib.Tactic

/- Strict source equation (6) error thresholds after multiplication by
s^(2h), expressed without fractional normalization of the valuation. -/
namespace Ree
set_option autoImplicit false

theorem derivative_D_strict_threshold {n : ℕ} (hn : 1 ≤ n) :
    q n * (q n + 2 * h n) + 2 * q n < q n * (2 * q n) := by
  have hh := h_ge_three hn
  have hm := Nat.mul_le_mul_right (h n) hh
  have hq := q_eq n
  have hb : 2 * h n + 2 < q n := by nlinarith
  have hp := Nat.mul_lt_mul_of_pos_left hb (q_pos n)
  nlinarith

theorem derivative_l_strict_threshold {n : ℕ} (hn : 1 ≤ n) :
    q n * h n + 2 * h n < q n * (2 * h n) := by
  have hq := q_ge_twentyseven hn
  have hm := Nat.mul_le_mul_right (h n) hq
  have hh := h_pos n
  nlinarith

end Ree
