/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.TracePolynomial
import Mathlib.Algebra.Ring.GeomSum

/-! The uniform binomial gap in the exponent `e`, including the resulting
integral polynomial witness for every nonlinear chart coefficient.
-/

namespace Suzuki

variable {R : Type*} [CommRing R] [CharP R 2]

theorem add_pow_twice_h (n : ℕ) (a t : R) :
    (a + t) ^ (2 * h n) = a ^ (2 * h n) + t ^ (2 * h n) := by
  have hp : 2 * h n = 2 ^ (n + 1) := by simp [h, pow_succ, Nat.mul_comm]
  rw [hp, add_pow_char_pow]

/-- All terms strictly between the linear and degree-`2h` terms vanish. -/
theorem binomial_gap (n : ℕ) (a t : R) :
    t ^ (2 * h n) ∣ (a + t) ^ e n - a ^ e n - a ^ (e n - 1) * t := by
  have hp : (a + t) ^ e n - a ^ e n - a ^ (e n - 1) * t =
      ((a + t) ^ (2 * h n * (h n - 1)) - a ^ (2 * h n * (h n - 1))) * (a + t) := by
    rw [e_eq, Nat.add_sub_cancel, pow_succ, pow_succ]
    ring
  rw [hp, pow_mul, pow_mul, add_pow_twice_h]
  apply dvd_mul_of_dvd_left
  simpa only [add_sub_cancel_left, pow_mul] using sub_dvd_pow_sub_pow (a ^ (2 * h n) + t ^ (2 * h n))
    (a ^ (2 * h n)) (h n - 1)

theorem scaled_binomial_gap (n : ℕ) (a u w : R) :
    u ^ (2 * h n) ∣ (a + u * w) ^ e n - a ^ e n - a ^ (e n - 1) * (u * w) := by
  apply dvd_trans _ (binomial_gap n a (u * w))
  rw [mul_pow]
  exact dvd_mul_right _ _

open Polynomial

/-- An integral polynomial witness, uniform in all coefficients of the chart. -/
theorem integral_binomial_error (n : ℕ) (a u : R) :
    ∃ E : R[X], (C a + C u * X) ^ e n =
      C (a ^ e n) + C (u * a ^ (e n - 1)) * X + C (u ^ (2 * h n)) * E := by
  obtain ⟨E, hE⟩ := scaled_binomial_gap n (C a) (C u) (X : R[X])
  refine ⟨E, ?_⟩
  simp only [← C_pow] at hE
  rw [C_mul]
  linear_combination hE

/-- After multiplication by `s=1/u`, the nonlinear chart error has an
integral polynomial factor and the factor `u^(2h-1)`. -/
theorem chart_input_integral_error {K : Type*} [Field K]
    (f : R →+* K) (n : ℕ) (a u : R) (hu : f u ≠ 0) :
    ∃ E : R[X], C ((f u)⁻¹) * (C (f a) + C (f u) * X) ^ e n =
      C ((f u)⁻¹ * (f a) ^ e n) + C ((f a) ^ (e n - 1)) * X +
        C ((f u) ^ (2 * h n - 1)) * E.map f := by
  obtain ⟨E, hE⟩ := integral_binomial_error n a u
  have hmap := congrArg (Polynomial.map f) hE
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_X, map_pow, map_mul] at hmap
  refine ⟨E, ?_⟩
  rw [hmap, mul_add, mul_add]
  have hh : 2 * h n = (2 * h n - 1) + 1 := by have := h_pos n; omega
  have hpow : (f u)⁻¹ * (f u) ^ (2 * h n) = (f u) ^ (2 * h n - 1) := by
    conv_lhs => rw [hh, pow_succ]
    field_simp
  simp only [← C_pow, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hu, one_mul, hpow]

end Suzuki
