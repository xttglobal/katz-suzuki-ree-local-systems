/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.CenterPolynomial
import Mathlib.RingTheory.PowerSeries.Basic

/-! An integral polynomial model of the center equation in `u = 1/s`.
Reduction at u=0 is computed exactly; thus integrality is obtained from a
polynomial with nonnegative exponents.
-/

namespace Suzuki

open Polynomial

variable {k : Type*} [CommRing k]

theorem h_sq_eq_pow (n : ℕ) : h n ^ 2 = 2 ^ (2 * n) := by
  simp [h, pow_mul, Nat.mul_comm]

theorem two_pow_le_h_sq (n i : ℕ) (hi : i ≤ 2 * n) : 2 ^ i ≤ h n ^ 2 := by
  rw [h_sq_eq_pow]
  exact Nat.pow_le_pow_right (by decide) hi

/-- The normalized center polynomial with coefficients integral in `u=1/s`. -/
noncomputable def normalizedCenter (n : ℕ) (u : k) : k[X] :=
  1 + ∑ i ∈ Finset.range (2 * n + 1),
    C (u ^ (h n ^ 2 - 2 ^ i)) * X ^ (h n * (e n - 1) + e n * 2 ^ i)

theorem normalizedCenter_zero (n : ℕ) :
    normalizedCenter n (0 : k) = 1 + X ^ (h n * D n) := by
  unfold normalizedCenter
  rw [Finset.sum_eq_single (2 * n)]
  · simp [← h_sq_eq_pow, center_degree]
  · intro i hi hne
    have hil : i < 2 * n := by simp only [Finset.mem_range] at hi; omega
    have hlt : 2 ^ i < h n ^ 2 := by
      rw [h_sq_eq_pow]
      exact Nat.pow_lt_pow_right (by decide) hil
    simp [zero_pow (Nat.sub_pos_of_lt hlt).ne']
  · simp

theorem normalizedCenter_map {l : Type*} [CommRing l] (f : k →+* l) (n : ℕ) (u : k) :
    (normalizedCenter n u).map f = normalizedCenter n (f u) := by
  simp [normalizedCenter, Polynomial.map_sum]

variable [CharP k 2]

theorem normalizedCenter_zero_factorization (n : ℕ) :
    normalizedCenter n (0 : k) = (1 + X ^ (q n - 1)) ^ (h n ^ 2) := by
  rw [normalizedCenter_zero, h_sq_eq_pow, add_pow_char_pow, one_pow, ← pow_mul]
  congr 1
  rw [← h_sq_eq_pow, D]
  ring

/-- The integral model over the power-series ring `k⟦u⟧`. -/
noncomputable def integralCenter (n : ℕ) : (PowerSeries k)[X] :=
  normalizedCenter n PowerSeries.X

theorem integralCenter_reduction (n : ℕ) :
    (integralCenter (k := k) n).map PowerSeries.constantCoeff =
      (1 + X ^ (q n - 1) : k[X]) ^ (h n ^ 2) := by
  rw [integralCenter, normalizedCenter_map]
  simp only [PowerSeries.constantCoeff_X]
  exact normalizedCenter_zero_factorization n

section Field

variable {K : Type*} [Field K]

/-- The model is exactly the source's center polynomial divided by `s^(h²)`. -/
theorem normalizedCenter_rescale (n : ℕ) (s : K) (hs : s ≠ 0) :
    C (s ^ (h n ^ 2)) * normalizedCenter n s⁻¹ = centerPolynomial n s := by
  simp only [normalizedCenter, centerPolynomial, V, frobeniusSum,
    mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hip : 2 ^ i ≤ h n ^ 2 := two_pow_le_h_sq n i (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [mul_pow, ← C_pow, pow_add, ← pow_mul, inv_pow_sub₀ hs hip]
  have hc : C (s ^ (h n ^ 2)) * C ((s ^ (h n ^ 2))⁻¹ * s ^ (2 ^ i)) = C (s ^ (2 ^ i)) := by
    rw [← C_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), one_mul]
  calc
    _ = (C (s ^ (h n ^ 2)) * C ((s ^ (h n ^ 2))⁻¹ * s ^ (2 ^ i))) *
      (X ^ (h n * (e n - 1)) * X ^ (e n * 2 ^ i)) := by ring
    _ = _ := by rw [hc]; ring

end Field
end Suzuki
