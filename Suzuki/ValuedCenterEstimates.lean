/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ApproximateCenterAlgebra
import Suzuki.BinomialGap
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! Bounds for both omitted terms of the center calculation. Divisibility
is proved in the valuation ring, so the quotient is integral.
-/

namespace Suzuki

variable {K Γ : Type*} [Field K] [CharP K 2] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

theorem valuation_binomial_gap (n : ℕ) (z t : K) (hz : v z ≤ 1) (ht : v t ≤ 1) :
    v ((z + t) ^ e n - z ^ e n - z ^ (e n - 1) * t) ≤ v t ^ (2 * h n) := by
  letI : CharP v.integer 2 := v.integer.subtype.charP Subtype.val_injective 2
  let z₀ : v.integer := ⟨z, hz⟩
  let t₀ : v.integer := ⟨t, ht⟩
  obtain ⟨d, hd⟩ := binomial_gap n z₀ t₀
  have hd' := congrArg (fun x : v.integer => (x : K)) hd
  change (z + t) ^ e n - z ^ e n - z ^ (e n - 1) * t = t ^ (2 * h n) * (d : K) at hd'
  rw [hd', map_mul, map_pow]
  simpa only [mul_one] using mul_le_mul_right d.property (v t ^ (2 * h n))

theorem center_exterior_gap {A : Type*} [CommRing A] [CharP A 2] (n : ℕ) (z t : A) :
    t ^ q n ∣ (z + t) ^ (h n * (e n - 1)) - z ^ (h n * (e n - 1)) := by
  rw [center_exponent, pow_mul, pow_mul, add_pow_q]
  simpa only [add_sub_cancel_left] using
    sub_dvd_pow_sub_pow (z ^ q n + t ^ q n) (z ^ q n) (h n - 1)

theorem valuation_center_exterior (n : ℕ) (z t : K) (hz : v z ≤ 1) (ht : v t ≤ 1) :
    v ((z + t) ^ (h n * (e n - 1)) - z ^ (h n * (e n - 1))) ≤ v t ^ q n := by
  letI : CharP v.integer 2 := v.integer.subtype.charP Subtype.val_injective 2
  let z₀ : v.integer := ⟨z, hz⟩
  let t₀ : v.integer := ⟨t, ht⟩
  obtain ⟨d, hd⟩ := center_exterior_gap n z₀ t₀
  have hd' := congrArg (fun x : v.integer => (x : K)) hd
  change (z + t) ^ (h n * (e n - 1)) - z ^ (h n * (e n - 1)) = t ^ q n * (d : K) at hd'
  rw [hd', map_mul, map_pow]
  simpa only [mul_one] using mul_le_mul_right d.property (v t ^ q n)

omit [CharP K 2] in
theorem valuation_V_bound (n : ℕ) (x : K) (g : Γ) (hg : 1 ≤ g) (hx : v x ≤ g) :
    v (V n x) ≤ g ^ (h n ^ 2) := by
  unfold V frobeniusSum
  apply v.map_sum_le
  intro i hi
  rw [map_pow]
  apply le_trans (pow_le_pow_left₀ zero_le hx _)
  apply pow_le_pow_right₀ hg
  have hi' := Finset.mem_range.mp hi
  change 2 ^ i ≤ (2 ^ n) ^ 2
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

omit [CharP K 2] in
theorem valuation_V_lt_one (n : ℕ) (x : K) (hx : v x < 1) : v (V n x) < 1 := by
  unfold V frobeniusSum
  apply v.map_sum_lt one_ne_zero
  intro i _
  rw [map_pow]
  exact pow_lt_one₀ zero_le hx (by positivity)

theorem valuation_scaled_gap_lt_one {n : ℕ} (hn : 1 ≤ n) (s z t : K)
    (hs : 1 < v s) (hz : v z ≤ 1) (ht : v t ≤ 1) (hts : v t ^ 2 = (v s)⁻¹) :
    v (s * ((z + t) ^ e n - z ^ e n - z ^ (e n - 1) * t)) < 1 := by
  have hs₀ : v s ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
  have hp : v s * v t ^ (2 * h n) = ((v s)⁻¹) ^ (h n - 1) := by
    rw [pow_mul, hts]
    conv_lhs => rw [show h n = h n - 1 + 1 by have := h_pos n; omega, pow_succ]
    rw [mul_left_comm, mul_inv_cancel₀ hs₀, mul_one]
  rw [map_mul]
  apply lt_of_le_of_lt (mul_le_mul_right (valuation_binomial_gap v n z t hz ht) (v s))
  rw [hp]
  exact pow_lt_one₀ zero_le ((inv_lt_one₀ (lt_trans zero_lt_one hs)).mpr hs)
    (by have := h_ge_two hn; omega)

theorem valuation_exterior_contribution (n : ℕ) (s z t : K)
    (hs : 1 ≤ v s) (hz : v z ≤ 1) (ht : v t ≤ 1) (hts : v t ^ 2 = (v s)⁻¹) :
    v (((z + t) ^ (h n * (e n - 1)) - z ^ (h n * (e n - 1))) *
      V n (s * (z + t) ^ e n)) ≤ 1 := by
  have hY : v (s * (z + t) ^ e n) ≤ v s := by
    rw [map_mul, map_pow]
    simpa only [mul_one] using mul_le_mul_right (pow_le_one₀ zero_le (v.map_add_le hz ht) (n := e n)) (v s)
  have hv := mul_le_mul' (valuation_center_exterior v n z t hz ht)
    (valuation_V_bound v n _ (v s) hs hY)
  rw [← map_mul] at hv
  apply le_trans hv
  rw [q_eq, pow_mul, hts, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hs)))]

theorem valuation_approximate_center_integral {n : ℕ} (hn : 1 ≤ n) (s z R : K)
    (hs : 1 < v s) (hz : z ≠ 0) (hzq : z ^ q n = z) (hvz : v z = 1)
    (hR : R ^ q n + R = s)
    (ht : v (approximateCenter n s z R - z) ≤ 1)
    (hts : v (approximateCenter n s z R - z) ^ 2 = (v s)⁻¹) :
    v ((centerPolynomial n s).eval (approximateCenter n s z R)) ≤ 1 := by
  have hs₀ : s ≠ 0 := v.ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hs))
  rw [center_error_decomposition n s z R hs₀ hz hzq hR]
  apply v.map_add_le
  · simpa only [add_sub_cancel] using valuation_exterior_contribution v n s z
      (approximateCenter n s z R - z) hs.le hvz.le ht hts
  · rw [map_mul, map_pow, hvz, one_pow, one_mul]
    apply le_of_lt (valuation_V_lt_one v n _ ?_)
    simpa only [add_sub_cancel] using valuation_scaled_gap_lt_one v hn s z
      (approximateCenter n s z R - z) hs hvz.le ht hts

end Suzuki
