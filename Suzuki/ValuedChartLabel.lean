/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.BinomialLeading

/-! The quadratic chart coefficient approaches its finite-field label
with the exact value predicted by the center-distance calculation.
-/

namespace Suzuki

variable {K Γ : Type*} [Field K] [CharP K 2] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

theorem valuation_odd_power_difference (m : ℕ) (hm : Odd m) (a t : K)
    (ha : v a = 1) (ht : v t < 1) :
    v ((a + t) ^ m - a ^ m) = v t := by
  by_cases ht₀ : t = 0
  · simp [ht₀]
  have htpos : 0 < v t := lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr ht₀).symm
  letI : CharP v.integer 2 := v.integer.subtype.charP Subtype.val_injective 2
  let a₀ : v.integer := ⟨a, ha.le⟩
  let t₀ : v.integer := ⟨t, ht.le⟩
  obtain ⟨d, hd⟩ := odd_binomial_gap m hm a₀ t₀
  have he := congrArg (fun x : v.integer => (x : K)) hd
  change (a + t) ^ m - a ^ m - a ^ (m - 1) * t = t ^ 2 * (d : K) at he
  have hrem : v ((a + t) ^ m - a ^ m - a ^ (m - 1) * t) < v t := by
    rw [he, map_mul, map_pow]
    apply (mul_le_of_le_one_right zero_le d.property).trans_lt
    rw [pow_two]
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht htpos
  have hmain : v (a ^ (m - 1) * t) = v t := by rw [map_mul, map_pow, ha, one_pow, one_mul]
  have hsplit : (a + t) ^ m - a ^ m = a ^ (m - 1) * t +
      ((a + t) ^ m - a ^ m - a ^ (m - 1) * t) := by ring
  rw [hsplit, v.map_add_eq_of_lt_left (hrem.trans_eq hmain.symm), hmain]

theorem valuation_chart_linear_difference {n : ℕ} (hn : 1 ≤ n) (a z : K)
    (hz : v z = 1) (hd : v (a - z) < 1) :
    v (a ^ (e n - 1) - z ^ (e n - 1)) = v (a - z) ^ (2 * h n) := by
  have he : e n - 1 = 2 * h n * (h n - 1) := by rw [e_eq, Nat.add_sub_cancel]
  have hp : a ^ (e n - 1) - z ^ (e n - 1) =
      (z ^ (2 * h n) + (a - z) ^ (2 * h n)) ^ (h n - 1) -
        (z ^ (2 * h n)) ^ (h n - 1) := by
    rw [← add_pow_twice_h, add_sub_cancel, he,
      pow_mul a (2 * h n) (h n - 1), pow_mul z (2 * h n) (h n - 1)]
  rw [hp, valuation_odd_power_difference v (h n - 1) (h_sub_one_odd hn)
    (z ^ (2 * h n)) ((a - z) ^ (2 * h n)) (by rw [map_pow, hz, one_pow])
      (by rw [map_pow]; exact pow_lt_one₀ zero_le hd (by have := h_pos n; omega)), map_pow]

theorem valuation_chart_linear_difference_scaled {n : ℕ} (hn : 1 ≤ n) (s a z : K)
    (hs : 1 < v s) (hz : v z = 1) (hd : v (a - z) ^ 2 = (v s)⁻¹) :
    v (a ^ (e n - 1) - z ^ (e n - 1)) = (v s ^ h n)⁻¹ := by
  have hnear : v (a - z) < 1 := by
    by_contra hh
    have hge : 1 ≤ v (a - z) ^ 2 := one_le_pow₀ (le_of_not_gt hh)
    rw [hd] at hge
    exact (not_le_of_gt ((inv_lt_one₀ (lt_trans zero_lt_one hs)).mpr hs)) hge
  rw [valuation_chart_linear_difference v hn a z hz hnear, pow_mul, hd, inv_pow]

end Suzuki
