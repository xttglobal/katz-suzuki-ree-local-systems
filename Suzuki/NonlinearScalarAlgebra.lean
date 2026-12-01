/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.BinomialLeading
import Suzuki.ApproximateCenterAlgebra

/-! The exact leading scalar error, before passing to valuations or
Artin--Schreier classes. The offset ratio measures its difference from
the linearized scalar input.
-/

namespace Suzuki

variable {K : Type*} [Field K]

def scalarLinearInput (n : ℕ) (s z w : K) : K := s * z ^ e n + z ^ (e n - 1) * w

def scalarInputError (n : ℕ) (s z w : K) : K := s * (z + w / s) ^ e n - scalarLinearInput n s z w

def scalarInputLeading (n : ℕ) (s z w : K) : K :=
  s * z ^ (e n - (2 * h n + 1)) * (w / s) ^ (2 * h n) * (z + w / s)

theorem scalarInputError_eq (n : ℕ) (s z w : K) (hs : s ≠ 0) :
    scalarInputError n s z w = s * ((z + w / s) ^ e n - z ^ e n - z ^ (e n - 1) * (w / s)) := by
  unfold scalarInputError scalarLinearInput
  field_simp
  ring

theorem scalarInputError_sub_leading (n : ℕ) (s z w : K) (hs : s ≠ 0) :
    scalarInputError n s z w - scalarInputLeading n s z w =
      s * ((z + w / s) ^ e n - z ^ e n - z ^ (e n - 1) * (w / s) -
        z ^ (e n - (2 * h n + 1)) * (w / s) ^ (2 * h n) * (z + w / s)) := by
  rw [scalarInputError_eq n s z w hs, scalarInputLeading]
  ring

theorem scalar_leading_coefficient {n : ℕ} (hn : 1 ≤ n) (z : K) (hz : z ≠ 0) (hzq : z ^ q n = z) :
    z ^ (e n * h n) * z ^ (e n - (2 * h n + 1)) = (z ^ (2 * h n))⁻¹ := by
  have hh := h_ge_two hn
  have he := e_add_twice_h n
  have hq := q_eq n
  have hsmall : 2 * h n + 1 ≤ e n := by nlinarith
  have hsub := Nat.sub_add_cancel hsmall
  have hex : e n * h n + (e n - (2 * h n + 1)) + 2 * h n = (q n - 1) * h n := by
    have hd := descent_exponent n
    unfold D at hd
    nlinarith
  rw [← one_div (z ^ (2 * h n)), eq_div_iff (pow_ne_zero _ hz)]
  rw [← pow_add, ← pow_add, hex, pow_mul, fixed_pow_q_sub_one n z hz hzq, one_pow]

theorem scalar_leading_ratio {n : ℕ} (hn : 1 ≤ n) (s z w : K) (hs : s ≠ 0)
    (hz : z ≠ 0) (hzq : z ^ q n = z) :
    (s * z ^ e n) ^ h n * scalarInputLeading n s z w =
      (z * s + w) * (w ^ (2 * h n) / s ^ h n) / z ^ (2 * h n) := by
  rw [scalarInputLeading, mul_pow, ← pow_mul]
  have hc := scalar_leading_coefficient hn z hz hzq
  have hs₂ : s ^ (2 * h n) = s ^ h n * s ^ h n := by rw [two_mul, pow_add]
  rw [div_pow, hs₂]
  calc
    _ = (z ^ (e n * h n) * z ^ (e n - (2 * h n + 1))) *
        ((z * s + w) * (w ^ (2 * h n) / s ^ h n)) := by field_simp
    _ = _ := by rw [hc]; ring

theorem scalar_linear_coefficient (n : ℕ) (z : K) (hz : z ≠ 0) (hzq : z ^ q n = z) :
    z / z ^ (2 * h n) = z ^ (e n - 1) := by
  apply (div_eq_iff (pow_ne_zero _ hz)).mpr
  rw [← pow_add, show e n - 1 + 2 * h n = q n by have := e_pos n; have := e_add_twice_h n; omega, hzq]

theorem scalar_leading_difference {n : ℕ} (hn : 1 ≤ n) (s z w : K) (hs : s ≠ 0)
    (hz : z ≠ 0) (hzq : z ^ q n = z) :
    (s * z ^ e n) ^ h n * scalarInputLeading n s z w - scalarLinearInput n s z w =
      (z * s + w) * (w ^ (2 * h n) / s ^ h n - z) / z ^ (2 * h n) := by
  rw [scalar_leading_ratio hn s z w hs hz hzq]
  have hl : scalarLinearInput n s z w = (z * s + w) * z / z ^ (2 * h n) := by
    rw [mul_div_assoc, scalar_linear_coefficient n z hz hzq, scalarLinearInput]
    have hzpow : z ^ e n = z ^ (e n - 1) * z := by
      conv_lhs => rw [← Nat.sub_add_cancel (e_pos n)]
      rw [pow_succ]
    rw [hzpow]
    ring
  rw [hl]
  ring

variable [CharP K 2]

theorem scalarLinearInput_offset (n : ℕ) (s z R : K) (hz : z ≠ 0)
    (hzq : z ^ q n = z) (hR : R ^ q n + R = s) :
    scalarLinearInput n s z (z * R + z ^ h n * R ^ (h n ^ 2)) =
      (z ^ e n * R) ^ q n + (z ^ e n * R) ^ (h n ^ 2) := by
  have hu : (z ^ e n * R) ^ q n + z ^ e n * R = s * z ^ e n := by
    rw [mul_pow, pow_right_comm z (e n) (q n), hzq, ← mul_add, hR, mul_comm]
  rw [scalarLinearInput, center_offset_identity n z R hz hzq, ← hu]
  simp [add_assoc, add_comm, add_left_comm, CharTwo.add_cancel_left]

theorem scalar_offset_ratio_difference (n : ℕ) (s z R : K) (hs : s ≠ 0)
    (hzq : z ^ q n = z) (hR : R ^ q n + R = s) :
    (z * R + z ^ h n * R ^ (h n ^ 2)) ^ (2 * h n) / s ^ h n - z =
      (z ^ (2 * h n) * R ^ (2 * h n) + z * R ^ h n) / s ^ h n := by
  have hz : (z ^ h n) ^ (2 * h n) = z := by
    rw [← pow_mul, show h n * (2 * h n) = q n by rw [q_eq]; ring, hzq]
  have hr : (R ^ (h n ^ 2)) ^ (2 * h n) = (R ^ q n) ^ h n := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    rw [q_eq]
    ring
  have hs' : s ^ h n = (R ^ q n) ^ h n + R ^ h n := by rw [← hR, add_pow_h]
  rw [add_pow_twice_h, mul_pow, mul_pow, hz, hr]
  field_simp
  rw [hs']
  ring_nf
  rw [CharTwo.neg_eq]

end Suzuki
