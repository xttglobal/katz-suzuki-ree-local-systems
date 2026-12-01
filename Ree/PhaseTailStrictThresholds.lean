/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.Parameters
import Mathlib.Tactic

/- The four weighted phase tails are strictly integral for every n >= 1.
The comparison is stated in integer powers of the intrinsic r value. -/
namespace Ree
set_option autoImplicit false

theorem phase_D_tail_strict_threshold {n : ℕ} (hn : 1 ≤ n) :
    q n * a n + 2 * q n < q n * (2 * q n) := by
  have hh := h_ge_three hn
  have hhh := Nat.mul_le_mul_right (h n) hh
  have hq := q_eq n
  have hb : 3 * h n + 3 < q n := by nlinarith
  have hm := Nat.mul_lt_mul_of_pos_left hb (q_pos n)
  unfold a
  nlinarith

theorem phase_m_tail_strict_threshold {n : ℕ} (hn : 1 ≤ n) :
    q n * (3 * h n + 2) + 6 * h n < q n * (6 * h n) := by
  have hh := h_ge_three hn
  have hm := Nat.mul_le_mul_right (q n) hh
  have hq := three_h_le_q n
  have hp := h_pos n
  nlinarith

theorem phase_l_tail_strict_threshold {n : ℕ} (hn : 1 ≤ n) :
    q n * (2 * h n + 1) + 3 * h n < q n * (3 * h n) := by
  have hh := h_ge_three hn
  have hm := Nat.mul_le_mul_right (q n) hh
  have hq := three_h_le_q n
  have hp := h_pos n
  nlinarith

theorem phase_e_tail_strict_threshold {n : ℕ} (hn : 1 ≤ n) :
    q n * 1 + 3 * h n < q n * (3 * h n) := by
  have hh := h_ge_three hn
  have hm := Nat.mul_le_mul_right (q n) hh
  have hq := three_h_le_q n
  have hp := h_pos n
  nlinarith

end Ree
