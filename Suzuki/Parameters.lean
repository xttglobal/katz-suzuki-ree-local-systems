/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-! Arithmetic parameters of the Suzuki Airy family.  All definitions use natural
numbers; the lemmas below discharge the truncation issues in `e` and `D`.
-/

namespace Suzuki

def h (n : ℕ) : ℕ := 2 ^ n
def q (n : ℕ) : ℕ := 2 ^ (2 * n + 1)
def e (n : ℕ) : ℕ := q n + 1 - 2 * h n
def D (n : ℕ) : ℕ := h n * (q n - 1)

theorem h_pos (n : ℕ) : 0 < h n := by
  exact pow_pos (by decide) _

theorem h_ge_two {n : ℕ} (hn : 1 ≤ n) : 2 ≤ h n := by
  exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)

theorem q_eq (n : ℕ) : q n = 2 * h n ^ 2 := by
  unfold q h
  rw [show 2 * n + 1 = n * 2 + 1 by omega, pow_add, pow_mul]
  simp [Nat.mul_comm]

theorem q_gt_one (n : ℕ) : 1 < q n := by
  unfold q
  exact Nat.one_lt_pow (by omega) (by decide)

theorem q_ge_eight {n : ℕ} (hn : 1 ≤ n) : 8 ≤ q n := by
  rw [q_eq]
  have := h_ge_two hn
  nlinarith

theorem twice_h_le_q (n : ℕ) : 2 * h n ≤ q n := by
  rw [q_eq]
  have := h_pos n
  nlinarith

theorem e_add_twice_h (n : ℕ) : e n + 2 * h n = q n + 1 := by
  exact Nat.sub_add_cancel (by have := twice_h_le_q n; omega)

theorem e_eq (n : ℕ) : e n = 2 * h n * (h n - 1) + 1 := by
  have := e_add_twice_h n
  have := h_pos n
  have := Nat.sub_add_cancel (show 1 ≤ h n by omega)
  rw [q_eq] at *
  nlinarith

theorem e_pos (n : ℕ) : 0 < e n := by
  rw [e_eq]
  omega

theorem e_odd (n : ℕ) : Odd (e n) := by
  rw [e_eq]
  exact ⟨h n * (h n - 1), by ring⟩

theorem e_mod_twice_h (n : ℕ) : e n % (2 * h n) = 1 := by
  rw [e_eq, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (by have := h_pos n; omega)

theorem descent_exponent (n : ℕ) : e n * (h n + 1) = D n + 1 := by
  have he := e_add_twice_h n
  have hq := q_eq n
  have hqpos : 1 ≤ q n := by have := h_pos n; nlinarith
  have hsub := Nat.sub_add_cancel hqpos
  unfold D
  nlinarith

theorem center_exponent (n : ℕ) : h n * (e n - 1) = q n * (h n - 1) := by
  rw [e_eq, Nat.add_sub_cancel, q_eq]
  ring

theorem center_degree (n : ℕ) :
    h n * (e n - 1) + e n * h n ^ 2 = h n * D n := by
  have hdes := descent_exponent n
  have he := e_pos n
  have hsub := Nat.sub_add_cancel (show 1 ≤ e n by omega)
  nlinarith

theorem scalar_exponent_inverse (n : ℕ) :
    e n * (h n + 1) = h n * (q n - 1) + 1 := descent_exponent n

theorem scalar_exponent_twice_h (n : ℕ) :
    e n * (2 * h n + 1) = (2 * h n - 1) * (q n - 1) + 2 * h n := by
  have he := e_add_twice_h n
  have hh := h_pos n
  have hq := q_eq n
  have hsub := Nat.sub_add_cancel (show 1 ≤ 2 * h n by omega)
  have hqsub := Nat.sub_add_cancel (show 1 ≤ q n by nlinarith)
  nlinarith

theorem e_coprime_q_sub_one (n : ℕ) : Nat.Coprime (e n) (q n - 1) := by
  have hd : Nat.gcd (e n) (q n - 1) ∣ 1 := by
    have h₁ := dvd_mul_of_dvd_left (Nat.gcd_dvd_left (e n) (q n - 1)) (h n + 1)
    have h₂ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right (e n) (q n - 1)) (h n)
    rw [scalar_exponent_inverse] at h₁
    exact (Nat.dvd_add_iff_right h₂).mpr h₁
  exact Nat.dvd_one.mp hd

end Suzuki
