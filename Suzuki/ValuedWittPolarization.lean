/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstIntegralWitt
import Suzuki.WittPhase

/-! Separate the sole possibly nonintegral term in Witt polarization. All
other terms are bounded in the valuation, and integral classes are
removed by the proved Henselian lifting theorem in the first field.
-/

namespace Suzuki

variable {K Γ : Type*} [Field K] [CharP K 2] [LinearOrderedCommGroupWithZero Γ]

def wittPolarRemainder (n : ℕ) (y t : K) : K :=
  y * t + y * frobeniusSum n (t ^ 2) + t * frobeniusSum (n - 1) (y ^ 2)

theorem Q_polarization_leading {n : ℕ} (hn : 1 ≤ n) (y t : K) :
    Q n (y + t) = Q n y + Q n t + W₂.pair 0 (y ^ h n * t) + W₂.pair 0 (wittPolarRemainder n y t) := by
  have he : frobeniusSum n (y ^ 2) = frobeniusSum (n - 1) (y ^ 2) + y ^ h n := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, frobeniusSum_succ]
    rw [← pow_mul]
    congr 2
    change 2 * 2 ^ (n - 1) = 2 ^ n
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [Q_polarization, he, add_assoc (Q n y + Q n t), W₂.pair_add_charTwo]
  simp only [add_zero, mul_zero]
  congr 1
  simp only [wittPolarRemainder]
  congr 1
  ring

omit [CharP K 2] in
theorem valuation_frobeniusSum_sq_le (v : Valuation K Γ) (n : ℕ) (t : K) (ht : v t ≤ 1) :
    v (frobeniusSum n (t ^ 2)) ≤ v t := by
  unfold frobeniusSum
  apply v.map_sum_le
  intro i _
  rw [map_pow, map_pow, ← pow_mul]
  simpa only [pow_one] using pow_le_pow_of_le_one (zero_le : 0 ≤ v t) ht
    (by have := pow_pos (by decide : 0 < (2 : ℕ)) i; omega : 1 ≤ 2 * 2 ^ i)

omit [CharP K 2] in
theorem valuation_wittPolarRemainder (v : Valuation K Γ) {n : ℕ} (hn : 1 ≤ n) (y t : K) (g : Γ)
    (hg : 1 ≤ g) (hy : v y ≤ g) (ht : v t ≤ 1) (hprod : v t * g ^ (h n - 1) ≤ 1) :
    v (wittPolarRemainder n y t) ≤ 1 := by
  have htprod : g * v t ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hg (by have := h_ge_two hn; omega : h n - 1 ≠ 0)) zero_le).trans hprod
  have hsum : v (frobeniusSum (n - 1) (y ^ 2)) ≤ g ^ (h n - 1) := by
    unfold frobeniusSum
    apply v.map_sum_le
    intro i hi
    rw [map_pow, map_pow, ← pow_mul]
    apply (pow_le_pow_left₀ zero_le hy _).trans
    apply pow_le_pow_right₀ hg
    have hi' := Finset.mem_range.mp hi
    have hlt : 2 ^ (i + 1) < h n := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [pow_succ] at hlt
    omega
  unfold wittPolarRemainder
  apply v.map_add_le
  · apply v.map_add_le
    · rw [map_mul]; exact (mul_le_mul_of_nonneg_right hy zero_le).trans htprod
    · rw [map_mul]
      exact (mul_le_mul' hy (valuation_frobeniusSum_sq_le v n t ht)).trans htprod
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hsum zero_le).trans hprod

variable (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ)

theorem first_pair_class_zero (a b : FirstExtension k n)
    (ha : firstValuation k n a ≤ 1) (hb : firstValuation k n b ≤ 1) :
    W₂.classMap (W₂.pair a b) = 0 := by
  let a₀ : firstValuationRing k n := ⟨a, ((firstValuationRing k n).valuation_le_one_iff a).mp ha⟩
  let b₀ : firstValuationRing k n := ⟨b, ((firstValuationRing k n).valuation_le_one_iff b).mp hb⟩
  have hh := first_integral_witt_class_zero k n (W₂.pair a₀ b₀)
  rw [W₂.map_pair] at hh
  exact hh

theorem first_secondClass_eq_of_integral_difference (a b : FirstExtension k n)
    (hab : firstValuation k n (a - b) ≤ 1) : W₂.secondClass a = W₂.secondClass b := by
  apply sub_eq_zero.mp
  rw [← map_sub, W₂.secondClass_apply]
  exact first_pair_class_zero k n 0 (a - b) (by simp) hab

theorem first_Q_class_zero (a : FirstExtension k n) (ha : firstValuation k n a ≤ 1) :
    W₂.classMap (Q n a) = 0 := by
  apply first_pair_class_zero k n a (quadraticSecond n a) ha
  rw [quadraticSecond, map_mul]
  exact (mul_le_mul' ha ((valuation_frobeniusSum_sq_le (firstValuation k n) n a ha).trans ha)).trans (by simp)

theorem first_Q_perturbation_class (hn : 1 ≤ n) (y t : FirstExtension k n)
    (g : (firstValuationRing k n).ValueGroup) (hg : 1 ≤ g) (hy : firstValuation k n y ≤ g)
    (ht : firstValuation k n t ≤ 1) (hprod : firstValuation k n t * g ^ (h n - 1) ≤ 1) :
    W₂.classMap (Q n (y + t)) = W₂.classMap (Q n y) + W₂.secondClass (y ^ h n * t) := by
  rw [Q_polarization_leading hn, map_add, map_add, map_add, first_Q_class_zero k n t ht,
    first_pair_class_zero k n 0 (wittPolarRemainder n y t) (by simp)
      (valuation_wittPolarRemainder (firstValuation k n) hn y t g hg hy ht hprod), add_zero, add_zero]
  rfl

end Suzuki
