/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.DerivativeBinomialBlocks
import Ladic.ValuationCharThreeBinomial
import Mathlib.Tactic

/- Equation (6) derivative remainders: the leading linear truncation,
the second constant truncation, the third linear truncation, and the
integral last Frobenius block are all bounded uniformly. -/
namespace Ree
set_option autoImplicit false
variable {K G : Type*} [CommRing K] [CharP K 3]
  [LinearOrderedCommMonoidWithZero G]

theorem derivative_D_tail_bound (v : Valuation K G) (n : ℕ) (t : K) (ht : v t ≤ 1) :
    v (1 - (1 + t ^ q n) ^ (q n - 1) - t ^ q n) ≤ v t ^ (2 * q n) := by
  have he : 1 - (1 + t ^ q n) ^ (q n - 1) - t ^ q n =
      -((1 + t ^ q n) ^ (q n - 1) - (1 - t ^ q n)) := by ring
  rw [he, v.map_neg]
  have hb := Ladic.valuation_charThree_linear_remainder_le v (q n - 1) (t ^ q n)
    (q_sub_one_mod_three n) (by rw [map_pow]; exact pow_le_one₀ zero_le ht)
  rw [v.map_pow, ← pow_mul (v t) (q n) 2, Nat.mul_comm (q n) 2] at hb
  exact hb

theorem derivative_m_tail_bound (v : Valuation K G) (n : ℕ) (t : K) (ht : v t ≤ 1) :
    v ((1 + t) * ((1 + t ^ (3 * h n)) ^ (q n - h n - 1) - 1)) ≤
      v t ^ (3 * h n) := by
  rw [map_mul]
  have hb := Ladic.valuation_one_add_pow_sub_one_le v (q n - h n - 1) (t ^ (3 * h n))
    (by rw [map_pow]; exact pow_le_one₀ zero_le ht)
  rw [v.map_pow] at hb
  calc
    _ ≤ 1 * v t ^ (3 * h n) := mul_le_mul' (v.map_add_le (by simp) ht) hb
    _ = _ := one_mul _

theorem derivative_l_tail_bound (v : Valuation K G) (n : ℕ) (t : K) (ht : v t ≤ 1) :
    v ((1 + t ^ h n) ^ (2 * q n - 3 * h n - 1) - (1 - t ^ h n)) ≤
      v t ^ (2 * h n) := by
  have hb := Ladic.valuation_charThree_linear_remainder_le v (2 * q n - 3 * h n - 1)
    (t ^ h n) (l_block_mod_three n)
    (by rw [map_pow]; exact pow_le_one₀ zero_le ht)
  rw [v.map_pow, ← pow_mul (v t) (h n) 2, Nat.mul_comm (h n) 2] at hb
  exact hb

theorem derivative_e_block_integral (v : Valuation K G) (n : ℕ) (t : K) (ht : v t ≤ 1) :
    v ((1 + t ^ (3 * h n)) ^ (h n - 1)) ≤ 1 := by
  rw [map_pow]
  apply pow_le_one₀ zero_le
  apply v.map_add_le (by simp)
  rw [map_pow]
  exact pow_le_one₀ zero_le ht

end Ree
