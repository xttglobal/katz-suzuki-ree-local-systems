/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationBinomialRemainder
import Ree.CharThree
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic

/- The characteristic-three linear and quadratic truncations have
uniform valuation bounds, independent of the exponent's size. -/
noncomputable section
namespace Ladic
set_option autoImplicit false
variable {K G : Type*} [CommRing K] [CharP K 3]
  [LinearOrderedCommMonoidWithZero G]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem valuation_charThree_linear_remainder_le (v : Valuation K G)
    (N : ℕ) (t : K) (hN : N % 3 = 2) (ht : v t ≤ 1) :
    v ((1 + t) ^ N - (1 - t)) ≤ v t ^ 2 := by
  have hc : (N : K) = -1 := by
    rw [CharP.cast_eq_mod K 3 N, hN]
    exact Ree.two_eq_neg_one
  have he := valuation_one_add_pow_linear_remainder_le v N t (by omega) ht
  simpa only [hc, neg_one_mul, sub_eq_add_neg] using he

theorem charThree_cubic_block_equation (J : ℕ) (t : K) :
    (1 + t) ^ (3 * J + 2) - (1 - t + t ^ 2) =
      (1 + t) ^ 2 * ((1 + t ^ 3) ^ J - 1) := by
  have h2 : (1 + t) ^ 2 = 1 - t + t ^ 2 := by
    rw [pow_two]
    have hc : (2 : K) = -1 := Ree.two_eq_neg_one
    linear_combination t * hc
  rw [pow_add, pow_mul, add_pow_char, one_pow, h2]
  ring

theorem valuation_charThree_quadratic_remainder_le (v : Valuation K G)
    (N : ℕ) (t : K) (hN : N % 3 = 2) (ht : v t ≤ 1) :
    v ((1 + t) ^ N - (1 - t + t ^ 2)) ≤ v t ^ 3 := by
  have hn : N = 3 * (N / 3) + 2 := by omega
  rw [hn, charThree_cubic_block_equation, map_mul, map_pow]
  have hunit : v (1 + t) ≤ 1 := v.map_add_le (by simp) ht
  have htail := valuation_one_add_pow_sub_one_le v (N / 3) (t ^ 3)
    (by rw [map_pow]; exact pow_le_one₀ zero_le ht)
  rw [v.map_pow] at htail
  calc
    _ ≤ 1 * v t ^ 3 := mul_le_mul'
      (pow_le_one₀ zero_le hunit) htail
    _ = _ := one_mul _

end Ladic
