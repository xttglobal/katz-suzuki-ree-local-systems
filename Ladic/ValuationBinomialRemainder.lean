/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/- Uniform finite binomial remainders, with coefficients controlled by
the valuation axioms. -/
noncomputable section
namespace Ladic
set_option autoImplicit false
open scoped BigOperators
variable {K G : Type*} [CommRing K] [LinearOrderedCommMonoidWithZero G]

def binomialRemainder (N k : ℕ) (t : K) : K :=
  ∑ j ∈ Finset.range (N + 1 - k), (N.choose (k + j) : K) * t ^ (k + j)

theorem valuation_natCast_le_one (v : Valuation K G) (N : ℕ) : v (N : K) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih (by simp)

theorem binomialRemainder_equation (N k : ℕ) (t : K) (hk : k ≤ N + 1) :
    (1 + t) ^ N =
      (∑ j ∈ Finset.range k, (N.choose j : K) * t ^ j) + binomialRemainder N k t := by
  have hs := Finset.sum_range_add (fun j => (N.choose j : K) * t ^ j) k (N + 1 - k)
  rw [Nat.add_sub_of_le hk] at hs
  rw [add_comm (1 : K) t, add_pow]
  simpa only [one_pow, mul_one, mul_comm, binomialRemainder] using hs

theorem valuation_binomialRemainder_le (v : Valuation K G) (N k : ℕ) (t : K)
    (ht : v t ≤ 1) : v (binomialRemainder N k t) ≤ v t ^ k := by
  apply v.map_sum_le
  intro j hj
  rw [map_mul, map_pow]
  calc
    _ ≤ 1 * v t ^ (k + j) := mul_le_mul_right' (valuation_natCast_le_one v _) _
    _ ≤ v t ^ k := by
      rw [one_mul]
      exact pow_le_pow_of_le_one zero_le ht (Nat.le_add_right k j)

theorem valuation_one_add_pow_sub_one_le (v : Valuation K G) (N : ℕ) (t : K)
    (ht : v t ≤ 1) : v ((1 + t) ^ N - 1) ≤ v t := by
  have he := binomialRemainder_equation N 1 t (by omega)
  simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at he
  rw [he, add_sub_cancel_left]
  simpa only [pow_one] using valuation_binomialRemainder_le v N 1 t ht

theorem valuation_one_add_pow_linear_remainder_le (v : Valuation K G)
    (N : ℕ) (t : K) (hN : 1 ≤ N) (ht : v t ≤ 1) :
    v ((1 + t) ^ N - (1 + (N : K) * t)) ≤ v t ^ 2 := by
  have he := binomialRemainder_equation N 2 t (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, mul_one] at he
  rw [he, add_sub_cancel_left]
  exact valuation_binomialRemainder_le v N 2 t ht

end Ladic
