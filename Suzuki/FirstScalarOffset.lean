/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ValuedScalarInput
import Suzuki.FirstValuation

/-! The offset ratio in the first extension has enough positive
valuation to remove the retained scalar error, including h = 2.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

local notation "s₁" => algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)
local notation "v₁" => firstValuation k n
local notation "R₁" => firstR k n

theorem first_offset_ratio_value (z : SuzukiField n) (hz : z ≠ 0) :
    v₁ (firstApproximateOffset k n c z ^ (2 * h n) / s₁ ^ h n - firstConstants k n c z) =
      v₁ R₁ ^ (2 * h n) / v₁ s₁ ^ h n := by
  have hs : s₁ ≠ 0 := (v₁).ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one (firstValuation_s_gt_one k n)))
  change v₁ ((firstConstants k n c z * R₁ + firstConstants k n c z ^ h n * R₁ ^ (h n ^ 2)) ^ (2 * h n) /
    s₁ ^ h n - firstConstants k n c z) = _
  rw [scalar_offset_ratio_difference n s₁ (firstConstants k n c z) R₁ hs
    (by rw [← map_pow, field_pow_q]) (firstR_equation k n), map_div₀, map_pow]
  congr 1
  apply ((v₁).map_add_eq_of_lt_left ?_).trans
  · rw [map_mul, map_pow, map_pow, firstValuation_constants k n c z hz, one_pow, one_mul]
  · rw [map_mul, map_mul, map_pow, map_pow, map_pow, firstValuation_constants k n c z hz, one_pow, one_mul, one_mul]
    exact pow_lt_pow_right₀ (firstValuation_R_gt_one k n) (by have := h_pos n; omega)

theorem first_offset_ratio_scaled_lt_one (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0) :
    v₁ s₁ * v₁ (firstApproximateOffset k n c z ^ (2 * h n) / s₁ ^ h n - firstConstants k n c z) < 1 := by
  rw [first_offset_ratio_value k n c z hz, ← mul_div_assoc]
  rw [div_lt_one₀ (pow_pos (lt_trans zero_lt_one (firstValuation_s_gt_one k n)) _),
    ← firstValuation_R_pow, ← pow_add, ← pow_mul]
  apply pow_lt_pow_right₀ (firstValuation_R_gt_one k n)
  have hh := h_ge_two hn
  rw [q_eq]
  nlinarith [sq_nonneg (h n - 2 : ℤ)]

theorem first_scalar_leading_difference_lt_one (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0) :
    v₁ ((s₁ * firstConstants k n c z ^ e n) ^ h n * scalarInputLeading n s₁ (firstConstants k n c z)
      (firstApproximateOffset k n c z) - scalarLinearInput n s₁ (firstConstants k n c z) (firstApproximateOffset k n c z)) < 1 := by
  have hs : s₁ ≠ 0 := (v₁).ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one (firstValuation_s_gt_one k n)))
  have hz₀ : firstConstants k n c z ≠ 0 := (_root_.map_ne_zero _).mpr hz
  rw [scalar_leading_difference hn s₁ (firstConstants k n c z) (firstApproximateOffset k n c z) hs hz₀
    (by rw [← map_pow, field_pow_q]), map_div₀, map_mul, map_pow, firstValuation_constants k n c z hz, one_pow, div_one]
  have hw : v₁ (firstApproximateOffset k n c z) ≤ v₁ s₁ := by
    rw [firstValuation_offset k n hn c z hz, ← firstValuation_R_pow]
    exact pow_le_pow_right₀ (firstValuation_R_gt_one k n).le (by rw [q_eq]; omega)
  have hlin : v₁ (firstConstants k n c z * s₁ + firstApproximateOffset k n c z) ≤ v₁ s₁ := by
    apply (v₁).map_add_le _ hw
    rw [map_mul, firstValuation_constants k n c z hz, one_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlin zero_le) (first_offset_ratio_scaled_lt_one k n c hn z hz)

theorem first_scalar_polar_difference_integral (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0) :
    v₁ (scalarLinearInput n s₁ (firstConstants k n c z) (firstApproximateOffset k n c z) ^ h n *
      scalarInputError n s₁ (firstConstants k n c z) (firstApproximateOffset k n c z) -
      scalarLinearInput n s₁ (firstConstants k n c z) (firstApproximateOffset k n c z)) ≤ 1 := by
  have ht : v₁ (firstApproximateOffset k n c z / s₁) ≤ 1 := by
    simpa only [firstApproximateCenter, approximateCenter, firstApproximateOffset, add_sub_cancel_left] using
      (firstValuation_approximate_center_distance_lt_one k n hn c z hz).le
  have hts : v₁ (firstApproximateOffset k n c z / s₁) ^ 2 = (v₁ s₁)⁻¹ := by
    simpa only [firstApproximateCenter, approximateCenter, firstApproximateOffset, add_sub_cancel_left] using
      firstValuation_approximate_center_distance_sq k n hn c z hz
  have ha := valuation_scalar_polar_leading_difference v₁ hn s₁ (firstConstants k n c z)
    (firstApproximateOffset k n c z) (firstValuation_s_gt_one k n) (firstValuation_constants k n c z hz).le
    ht hts (firstValuation_offset_sq k n hn c z hz)
  have hb := first_scalar_leading_difference_lt_one k n c hn z hz
  have hh := (v₁).map_add_le ha hb.le
  simpa only [sub_add_sub_cancel] using hh

end Suzuki
