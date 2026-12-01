/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.Parameters
import Mathlib.Tactic

/- Every discarded recentering term is strictly integral for n >= 1. -/
namespace Ree
set_option autoImplicit false

theorem recenter_D_tail_threshold {n : ℕ} (hn : 1 ≤ n) : a n < (h n + 1) * q n := by
  have hh := h_ge_three hn
  have hm := Nat.mul_le_mul_right (q n) hh
  have hq := three_h_le_q n
  unfold a
  nlinarith

theorem recenter_m_tail_threshold {n : ℕ} (hn : 1 ≤ n) :
    3 * h n + 2 < (h n + 1) * (3 * h n) := by
  have hh := h_ge_three hn
  nlinarith

theorem recenter_l_tail_threshold {n : ℕ} (hn : 1 ≤ n) :
    2 * h n + 1 < (h n + 1) * h n := by
  have hh := h_ge_three hn
  have hm := Nat.mul_le_mul_right (h n) hh
  nlinarith

theorem recenter_e_tail_threshold {n : ℕ} (hn : 1 ≤ n) :
    1 < (h n + 1) * (3 * h n) := by
  have hh := h_ge_three hn
  nlinarith

theorem recenter_quadratic_tail_threshold {n : ℕ} (hn : 1 ≤ n) :
    q n * h n + 3 * h n < q n * (3 * h n) := by
  have hq := q_ge_twentyseven hn
  have hm := Nat.mul_le_mul_right (h n) hq
  have hh := h_pos n
  nlinarith

end Ree
