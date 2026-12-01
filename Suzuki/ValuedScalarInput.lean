/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.NonlinearScalarAlgebra

/-! Bounds on the nonlinear scalar input at an offset of value |s|^(1/2).
They retain both leading terms and control the full remaining polynomial.
-/

namespace Suzuki

theorem scaled_half_power {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (g d : Γ) (hg : g ≠ 0) (hd : d ^ 2 = g⁻¹) (m : ℕ) (hm : 1 ≤ m) :
    g * d ^ (2 * m) = (g ^ (m - 1))⁻¹ := by
  rw [pow_mul, hd]
  conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  rw [mul_left_comm, mul_inv_cancel₀ hg, mul_one, inv_pow]

variable {K Γ : Type*} [Field K] [CharP K 2] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

theorem valuation_scalarInputError_bound (n : ℕ) (s z w : K) (hs : 1 < v s) (hz : v z ≤ 1)
    (ht : v (w / s) ≤ 1) (hts : v (w / s) ^ 2 = (v s)⁻¹) :
    v (scalarInputError n s z w) ≤ (v s ^ (h n - 1))⁻¹ := by
  have hs₀ : s ≠ 0 := v.ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hs))
  rw [scalarInputError_eq n s z w hs₀, map_mul]
  apply (mul_le_mul_of_nonneg_left (valuation_binomial_gap v n z (w / s) hz ht) zero_le).trans_eq
  exact scaled_half_power (v s) (v (w / s)) (ne_of_gt (lt_trans zero_lt_one hs)) hts (h n) (h_pos n)

omit [CharP K 2] in
theorem valuation_scalarInputLeading_bound (n : ℕ) (s z w : K) (hs : 1 < v s) (hz : v z ≤ 1)
    (ht : v (w / s) ≤ 1) (hts : v (w / s) ^ 2 = (v s)⁻¹) :
    v (scalarInputLeading n s z w) ≤ (v s ^ (h n - 1))⁻¹ := by
  rw [scalarInputLeading, map_mul, map_mul, map_mul, map_pow, map_pow]
  have hzpow : v z ^ (e n - (2 * h n + 1)) ≤ 1 := pow_le_one₀ zero_le hz
  calc
    _ ≤ (v s * 1 * v (w / s) ^ (2 * h n)) * 1 :=
      mul_le_mul' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzpow zero_le) zero_le) (v.map_add_le hz ht)
    _ = (v s ^ (h n - 1))⁻¹ := by
      rw [mul_one, mul_one]
      exact scaled_half_power (v s) (v (w / s)) (ne_of_gt (lt_trans zero_lt_one hs)) hts (h n) (h_pos n)

theorem valuation_scalarInputRemainder_bound {n : ℕ} (hn : 1 ≤ n) (s z w : K) (hs : 1 < v s)
    (hz : v z ≤ 1) (ht : v (w / s) ≤ 1) (hts : v (w / s) ^ 2 = (v s)⁻¹) :
    v (scalarInputError n s z w - scalarInputLeading n s z w) ≤ (v s ^ (2 * h n - 1))⁻¹ := by
  have hs₀ : s ≠ 0 := v.ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hs))
  rw [scalarInputError_sub_leading n s z w hs₀, map_mul]
  apply (mul_le_mul_of_nonneg_left (valuation_binomial_leading_gap v hn z (w / s) hz ht) zero_le).trans_eq
  rw [show 4 * h n = 2 * (2 * h n) by omega]
  exact scaled_half_power (v s) (v (w / s)) (ne_of_gt (lt_trans zero_lt_one hs)) hts (2 * h n)
    (by have := h_pos n; omega)

omit [CharP K 2] in
theorem valuation_scalarLinearInput_le (n : ℕ) (s z w : K) (hs : 1 ≤ v s) (hz : v z ≤ 1)
    (hws : v w ^ 2 = v s) : v (scalarLinearInput n s z w) ≤ v s := by
  have hw : v w ≤ v s := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
    rw [hws]
    exact le_self_pow₀ hs (by decide)
  unfold scalarLinearInput
  apply v.map_add_le
  · rw [map_mul, map_pow]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le hz (n := e n)) (zero_le : 0 ≤ v s)
  · rw [map_mul, map_pow]
    simpa only [one_mul] using mul_le_mul' (pow_le_one₀ zero_le hz (n := e n - 1)) hw

theorem valuation_scalar_polar_leading_difference {n : ℕ} (hn : 1 ≤ n) (s z w : K) (hs : 1 < v s)
    (hz : v z ≤ 1) (ht : v (w / s) ≤ 1) (hts : v (w / s) ^ 2 = (v s)⁻¹) (hws : v w ^ 2 = v s) :
    v (scalarLinearInput n s z w ^ h n * scalarInputError n s z w -
      (s * z ^ e n) ^ h n * scalarInputLeading n s z w) ≤ 1 := by
  have hpositive : 0 < v s := lt_trans zero_lt_one hs
  have hy := valuation_scalarLinearInput_le v n s z w hs.le hz hws
  have hrem := valuation_scalarInputRemainder_bound v hn s z w hs hz ht hts
  have hlead := valuation_scalarInputLeading_bound v n s z w hs hz ht hts
  have hp : v w ^ h n ≤ v s ^ (h n - 1) := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
    rw [pow_right_comm (v w) (h n) 2, hws, ← pow_mul]
    exact pow_le_pow_right₀ hs.le (by have := h_ge_two hn; omega)
  have hdiff : v (scalarLinearInput n s z w ^ h n - (s * z ^ e n) ^ h n) ≤ v s ^ (h n - 1) := by
    rw [scalarLinearInput, add_pow_h, add_sub_cancel_left, map_pow, map_mul, map_pow]
    have hvzw : v z ^ (e n - 1) * v w ≤ v w := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hz (n := e n - 1)) (zero_le : 0 ≤ v w)
    exact (pow_le_pow_left₀ zero_le hvzw (h n)).trans hp
  have he : scalarLinearInput n s z w ^ h n * scalarInputError n s z w -
      (s * z ^ e n) ^ h n * scalarInputLeading n s z w =
      scalarLinearInput n s z w ^ h n * (scalarInputError n s z w - scalarInputLeading n s z w) +
      (scalarLinearInput n s z w ^ h n - (s * z ^ e n) ^ h n) * scalarInputLeading n s z w := by ring
  rw [he]
  apply v.map_add_le
  · rw [map_mul, map_pow]
    apply (mul_le_mul' (pow_le_pow_left₀ zero_le hy (h n)) hrem).trans
    rw [mul_inv_le_iff₀ (pow_pos hpositive _), one_mul]
    exact pow_le_pow_right₀ hs.le (by have := h_pos n; omega)
  · rw [map_mul]
    apply (mul_le_mul' hdiff hlead).trans_eq
    exact mul_inv_cancel₀ (pow_ne_zero _ hpositive.ne')

end Suzuki
