/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.CenterPolynomial
import Suzuki.AiryPhase

/-! Exact cancellation of the polar main terms at the prescribed
approximate center. Valuation bounds for the remaining terms are separate.
-/

namespace Suzuki

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem fixed_pow_q_sub_one (n : ℕ) (z : K) (hz : z ≠ 0) (hzq : z ^ q n = z) :
    z ^ (q n - 1) = 1 := by
  apply mul_right_cancel₀ hz
  rw [← pow_succ, Nat.sub_add_cancel (by have := q_gt_one n; omega), hzq, one_mul]

theorem center_offset_coefficient (n : ℕ) (z : K) (hz : z ≠ 0) (hzq : z ^ q n = z) :
    z ^ (e n - 1) * z ^ h n = (z ^ e n) ^ (h n ^ 2) := by
  apply CharTwo.sq_injective
  change (z ^ (e n - 1) * z ^ h n) ^ 2 = ((z ^ e n) ^ (h n ^ 2)) ^ 2
  rw [← pow_add, ← pow_mul, ← pow_mul, show h n ^ 2 * 2 = q n by rw [q_eq]; omega,
    pow_right_comm z (e n) (q n), hzq]
  have he : (e n - 1 + h n) * 2 = e n + (q n - 1) := by
    have := e_pos n
    have := e_add_twice_h n
    have := q_gt_one n
    omega
  rw [he, pow_add, fixed_pow_q_sub_one n z hz hzq, mul_one]

theorem center_offset_identity (n : ℕ) (z R : K) (hz : z ≠ 0) (hzq : z ^ q n = z) :
    z ^ (e n - 1) * (z * R + z ^ h n * R ^ (h n ^ 2)) =
      (z ^ e n * R) ^ (h n ^ 2) + z ^ e n * R := by
  rw [mul_add, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel (by have := e_pos n; omega), ← mul_assoc,
    center_offset_coefficient n z hz hzq, mul_pow, add_comm]

omit [CharP K 2] in
theorem center_main_coefficient (n : ℕ) (z : K) (hz : z ≠ 0) (hzq : z ^ q n = z) :
    z ^ (h n * (e n - 1)) * (z ^ e n) ^ (h n ^ 2) = 1 := by
  rw [← pow_mul, ← pow_add, center_degree, D]
  have he : h n * (h n * (q n - 1)) = (q n - 1) * (h n ^ 2) := by ring
  rw [he, pow_mul, fixed_pow_q_sub_one n z hz hzq, one_pow]

theorem approximate_center_main_cancel (n : ℕ) (s z R : K)
    (hz : z ≠ 0) (hzq : z ^ q n = z) (hR : R ^ q n + R = s) :
    s ^ (h n ^ 2) + z ^ (h n * (e n - 1)) *
      V n (s * z ^ e n + z ^ (e n - 1) * (z * R + z ^ h n * R ^ (h n ^ 2))) = 0 := by
  rw [V_add, center_offset_identity n z R hz hzq,
    approximate_center_trace n (z ^ e n) R s (by rw [pow_right_comm, hzq]) hR]
  have htrace : V n (s * z ^ e n) + frobeniusSum (2 * n) (s * z ^ e n) =
      (s * z ^ e n) ^ (h n ^ 2) := by
    rw [V, frobeniusSum_succ]
    have he : 2 ^ (2 * n) = h n ^ 2 := by simp [h, pow_mul, Nat.mul_comm]
    simp [he, add_comm, CharTwo.add_cancel_left]
  rw [htrace, mul_pow, mul_left_comm, center_main_coefficient n z hz hzq, mul_one,
    CharTwo.add_self_eq_zero]

theorem center_error_decomposition (n : ℕ) (s z R : K)
    (hs : s ≠ 0) (hz : z ≠ 0) (hzq : z ^ q n = z) (hR : R ^ q n + R = s) :
    (centerPolynomial n s).eval (approximateCenter n s z R) =
      ((approximateCenter n s z R) ^ (h n * (e n - 1)) - z ^ (h n * (e n - 1))) *
        V n (s * (approximateCenter n s z R) ^ e n) +
      z ^ (h n * (e n - 1)) * V n
        (s * ((approximateCenter n s z R) ^ e n - z ^ e n -
          z ^ (e n - 1) * (approximateCenter n s z R - z))) := by
  let a := approximateCenter n s z R
  let w := z * R + z ^ h n * R ^ (h n ^ 2)
  have haw : s * (a - z) = w := by
    dsimp [a, approximateCenter]
    field_simp
    dsimp [w]
    ring
  have heq : s * a ^ e n = (s * z ^ e n + z ^ (e n - 1) * w) +
      s * (a ^ e n - z ^ e n - z ^ (e n - 1) * (a - z)) := by
    rw [← haw]
    ring
  have hcancel := approximate_center_main_cancel n s z R hz hzq hR
  rw [centerPolynomial_eval]
  change s ^ (h n ^ 2) + a ^ (h n * (e n - 1)) * V n (s * a ^ e n) = _
  have hv := congrArg (V n) heq
  rw [V_add] at hv
  linear_combination hcancel + z ^ (h n * (e n - 1)) * hv

end Suzuki
