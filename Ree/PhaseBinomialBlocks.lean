/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.Parameters
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic

/- Exact Frobenius factorizations of all four Ree phase exponents.
These replace large finite Lucas computations with uniform identities. -/
noncomputable section
namespace Ree
set_option autoImplicit false

theorem m_cubic_block_exponent (n : ℕ) :
    m n = 3 * h n * (q n - h n - 1) + 2 := by
  have hle : h n + 1 ≤ q n := by
    have hh := h_pos n
    rw [q_eq]
    nlinarith
  have he : (e n : ℤ) + 3 * (h n : ℤ) = (q n : ℤ) + 1 := by exact_mod_cast e_add n
  have hq : (q n : ℤ) = 3 * (h n : ℤ) ^ 2 := by exact_mod_cast q_eq n
  unfold m
  zify [show h n ≤ q n by omega, show 1 ≤ q n - h n by omega]
  linear_combination (3 * (h n : ℤ) + 2) * he + 2 * hq

theorem m_block_mod_three {n : ℕ} (hn : 1 ≤ n) : (q n - h n - 1) % 3 = 2 := by
  have hq : q n % 3 = 0 := by rw [q_eq]; omega
  have hh : h n % 3 = 0 := Nat.mod_eq_zero_of_dvd (three_dvd_h hn)
  have hle : h n + 1 ≤ q n := by
    have hh := h_pos n
    rw [q_eq]
    nlinarith
  omega

theorem l_block_mod_three (n : ℕ) : (2 * q n - 3 * h n - 1) % 3 = 2 := by
  have hq : q n % 3 = 0 := by rw [q_eq]; omega
  have hle : 3 * h n + 1 ≤ 2 * q n := by
    have := three_h_le_q n
    have := h_pos n
    omega
  omega

theorem q_sub_one_mod_three (n : ℕ) : (q n - 1) % 3 = 2 := by
  have hq : q n % 3 = 0 := by rw [q_eq]; omega
  have := q_pos n
  omega

variable {K : Type*} [CommRing K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem one_add_pow_three_h (n : ℕ) (t : K) :
    (1 + t) ^ (3 * h n) = 1 + t ^ (3 * h n) := by
  have he : 3 * h n = 3 ^ (n + 1) := by rw [h, pow_succ]; ring
  rw [he, add_pow_char_pow, one_pow]

theorem phase_D_binomial_block (n : ℕ) (t : K) :
    (1 + t) ^ D n = (1 + t) * (1 + t ^ q n) ^ (q n - 1) := by
  have he : (1 + t) ^ q n = 1 + t ^ q n := by
    simp only [q, add_pow_char_pow, one_pow]
  rw [D_sub_one, pow_succ, pow_mul, he]
  ring

theorem phase_m_binomial_block (n : ℕ) (t : K) :
    (1 + t) ^ m n = (1 + t) ^ 2 * (1 + t ^ (3 * h n)) ^ (q n - h n - 1) := by
  rw [m_cubic_block_exponent, pow_add, pow_mul, one_add_pow_three_h]
  ring

theorem phase_l_binomial_block (n : ℕ) (t : K) :
    (1 + t) ^ l n = (1 + t) * (1 + t ^ h n) ^ (2 * q n - 3 * h n - 1) := by
  have he : (1 + t) ^ h n = 1 + t ^ h n := by
    simp only [h, add_pow_char_pow, one_pow]
  rw [l_sub_one, pow_succ, pow_mul, he]
  ring

theorem phase_e_binomial_block (n : ℕ) (t : K) :
    (1 + t) ^ e n = (1 + t) * (1 + t ^ (3 * h n)) ^ (h n - 1) := by
  rw [e_eq_three_h_mul, pow_succ, pow_mul, one_add_pow_three_h]
  ring

end Ree
