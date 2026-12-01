/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittStationaryAlgebra
import Suzuki.AiryPhase

/-! At an exact center the full stationary scalar is the negative of its
quadratic Witt phase. The proof uses the center polynomial directly.
-/

namespace Suzuki

variable {K : Type*} [Field K] [CharP K 2]

theorem secondClass_diagonal_stationary (n : ℕ) (y : K) :
    W₂.secondClass (y ^ h n * V n y) = W₂.secondClass (y ^ 2) := by
  have hh := secondClass_polar_stationary n y y
  have he : y * y + y * frobeniusSum n (y ^ 2) + y * frobeniusSum n (y ^ 2) = y ^ 2 := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, pow_two]
  rw [he] at hh
  exact hh.symm

theorem center_root_fourier_power (n : ℕ) (s a : K)
    (ha : (centerPolynomial n s).IsRoot a) :
    (s ^ (h n + 1) * a) ^ h n = (s * a ^ e n) ^ h n * V n (s * a ^ e n) := by
  have hc : a ^ (h n * (e n - 1)) * V n (s * a ^ e n) = s ^ (h n ^ 2) := by
    have he := ha
    rw [Polynomial.IsRoot, centerPolynomial_eval] at he
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right he
  have hp : e n * h n = h n + h n * (e n - 1) := by
    calc
      _ = ((e n - 1) + 1) * h n := by rw [Nat.sub_add_cancel (e_pos n)]
      _ = _ := by ring
  calc
    _ = s ^ (h n + h n ^ 2) * a ^ h n := by
      rw [mul_pow, ← pow_mul]
      congr 2
      ring
    _ = s ^ h n * a ^ h n * (s ^ (h n ^ 2)) := by rw [pow_add]; ring
    _ = s ^ h n * a ^ h n * (a ^ (h n * (e n - 1)) * V n (s * a ^ e n)) := by rw [hc]
    _ = _ := by
      rw [mul_pow, ← pow_mul a, hp, pow_add]
      ring

theorem center_root_fourier_class (n : ℕ) (s a : K)
    (ha : (centerPolynomial n s).IsRoot a) :
    W₂.secondClass (s ^ (h n + 1) * a) = W₂.secondClass ((s * a ^ e n) ^ 2) := by
  rw [← W₂.secondClass_pow_h n (s ^ (h n + 1) * a), center_root_fourier_power n s a ha,
    secondClass_diagonal_stationary]

theorem localPhase_at_center_class (n : ℕ) (s a : K)
    (ha : (centerPolynomial n s).IsRoot a) :
    W₂.classMap (localPhase n s a) = -W₂.classMap (Q n (s * a ^ e n)) := by
  rw [localPhase, map_add]
  change W₂.classMap (Q n (s * a ^ e n)) + W₂.secondClass (s ^ (h n + 1) * a) = _
  rw [center_root_fourier_class n s a ha, ← map_neg]
  change W₂.classMap (Q n (s * a ^ e n)) + W₂.classMap (W₂.pair 0 ((s * a ^ e n) ^ 2)) = _
  rw [← map_add]
  congr 1
  simp only [Q, W₂.pair_add_charTwo, W₂.pair_neg, add_zero, mul_zero]

end Suzuki
