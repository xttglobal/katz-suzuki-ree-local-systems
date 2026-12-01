/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittPhase
import Suzuki.CenterPolynomial

/-! The stationary linear term in the AS-Witt quotient. Taking a finite
Frobenius power expresses it through the center polynomial, so the
calculation needs no adjoined inverse-Frobenius elements.
-/

namespace Suzuki

variable {K : Type*} [CommRing K] [CharP K 2]

omit [CharP K 2] in
theorem frobeniusSum_succ_start (n : ℕ) (x : K) :
    frobeniusSum (n + 1) x = x + frobeniusSum n (x ^ 2) := by
  unfold frobeniusSum
  rw [Finset.sum_range_succ', add_comm]
  simp only [pow_zero, pow_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, pow_succ]
  congr 1
  omega

theorem frobeniusSum_pow_two_pow (m n : ℕ) (x : K) :
    frobeniusSum m (x ^ (2 ^ n)) = frobeniusSum m x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, frobeniusSum_sq, ih, pow_mul]

theorem secondClass_adjoint_frobeniusSum (n : ℕ) (y t : K) :
    W₂.secondClass (y * frobeniusSum n (t ^ 2)) = W₂.secondClass (t ^ h n * frobeniusSum n y) := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
      rw [frobeniusSum_succ n (t ^ 2), mul_add, map_add, ih,
        frobeniusSum_succ_start n y, mul_add, map_add, frobeniusSum_sq]
      have hp : (t ^ 2) ^ (2 ^ n) = t ^ h (n + 1) := by
        rw [← pow_mul]
        congr 1
        simp [h, pow_succ, Nat.mul_comm]
      have he : t ^ h (n + 1) * frobeniusSum n y ^ 2 = (t ^ h n * frobeniusSum n y) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        congr 2
      rw [hp, he, W₂.secondClass_pow_two]
      rw [mul_comm y (t ^ h (n + 1))]
      exact add_comm _ _

omit [CharP K 2] in
theorem V_middle_decomposition (n : ℕ) (y : K) :
    V n y = y ^ h n + frobeniusSum n y + frobeniusSum n (y ^ (2 * h n)) := by
  rw [V, show 2 * n + 1 = n + (n + 1) by omega, frobeniusSum_add_length,
    frobeniusSum_succ_start, ← pow_mul]
  change frobeniusSum n y + (y ^ h n + frobeniusSum n (y ^ (h n * 2))) = _
  rw [Nat.mul_comm (h n) 2]
  ring

theorem secondClass_polar_stationary (n : ℕ) (y t : K) :
    W₂.secondClass (y * t + y * frobeniusSum n (t ^ 2) + t * frobeniusSum n (y ^ 2)) =
      W₂.secondClass (t ^ h n * V n y) := by
  rw [map_add, map_add, secondClass_adjoint_frobeniusSum]
  have h₁ : W₂.secondClass (y * t) = W₂.secondClass (t ^ h n * y ^ h n) := by
    rw [← mul_pow, mul_comm, W₂.secondClass_pow_h]
  have h₂ : W₂.secondClass (t * frobeniusSum n (y ^ 2)) =
      W₂.secondClass (t ^ h n * frobeniusSum n (y ^ (2 * h n))) := by
    have hp : frobeniusSum n ((y ^ 2) ^ h n) = frobeniusSum n (y ^ 2) ^ h n :=
      frobeniusSum_pow_two_pow n n (y ^ 2)
    rw [pow_mul, hp, ← mul_pow, W₂.secondClass_pow_h]
  rw [h₁, h₂, ← map_add, ← map_add, V_middle_decomposition]
  congr 1
  ring

theorem secondClass_stationary_center (n : ℕ) (s a d : K) :
    W₂.secondClass ((s * a ^ e n) * (a ^ (e n - 1) * d) +
      (s * a ^ e n) * frobeniusSum n ((a ^ (e n - 1) * d) ^ 2) +
      (a ^ (e n - 1) * d) * frobeniusSum n ((s * a ^ e n) ^ 2) + s ^ h n * d) =
      W₂.secondClass ((centerPolynomial n s).eval a * d ^ h n) := by
  rw [map_add, secondClass_polar_stationary]
  have hf : W₂.secondClass (s ^ h n * d) = W₂.secondClass (s ^ (h n ^ 2) * d ^ h n) := by
    rw [pow_two, pow_mul, ← mul_pow, W₂.secondClass_pow_h]
  rw [hf, ← map_add, centerPolynomial_eval, mul_pow, ← pow_mul]
  rw [Nat.mul_comm (e n - 1) (h n)]
  congr 1
  ring

end Suzuki
