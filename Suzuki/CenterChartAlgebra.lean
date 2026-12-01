/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ValuedCenterEstimates

/-! Polynomial identities for the bounded center chart, including integral
polynomial witnesses for its input and outer-factor remainders.
-/

namespace Suzuki

open Polynomial

variable {A : Type*} [CommRing A] [CharP A 2]

theorem integral_exterior_error (n : ℕ) (a u : A) :
    ∃ F : A[X], (C a + C u * X) ^ (h n * (e n - 1)) =
      C (a ^ (h n * (e n - 1))) + C (u ^ q n) * F := by
  have hd : C (u ^ q n) ∣ (C a + C u * X) ^ (h n * (e n - 1)) -
      (C a) ^ (h n * (e n - 1)) := by
    apply dvd_trans _ (center_exterior_gap n (C a) (C u * (X : A[X])))
    rw [mul_pow, C_pow]
    exact dvd_mul_right _ _
  obtain ⟨F, hF⟩ := hd
  refine ⟨F, ?_⟩
  rw [← C_pow] at hF
  linear_combination hF

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def centerChart (n : ℕ) (s a : K) : K[X] :=
  (centerPolynomial n s).comp (C a + C s⁻¹ * X)

omit [CharP K 2] in
theorem centerChart_eval (n : ℕ) (s a d : K) :
    (centerChart n s a).eval d = (centerPolynomial n s).eval (a + s⁻¹ * d) := by
  simp [centerChart]

theorem centerChart_derivative (n : ℕ) (s a : K) (hs : s ≠ 0) :
    (centerChart n s a).derivative = (C a + C s⁻¹ * X) ^ (h n * (e n - 1) + e n - 1) := by
  rw [centerChart, derivative_comp, centerPolynomial_derivative]
  simp only [mul_comp, pow_comp, C_comp, X_comp, derivative_add, derivative_C,
    derivative_mul, derivative_X, zero_add, zero_mul, mul_one]
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul]

theorem centerChart_error_identity (n : ℕ) (s a : K) (E F : K[X])
    (hE : C s * (C a + C s⁻¹ * X) ^ e n =
      C (s * a ^ e n) + C (a ^ (e n - 1)) * X + E)
    (hF : (C a + C s⁻¹ * X) ^ (h n * (e n - 1)) =
      C (a ^ (h n * (e n - 1))) + F) :
    centerChart n s a = C ((centerPolynomial n s).eval a) +
      C (a ^ (h n * (e n - 1))) * V n (C (a ^ (e n - 1)) * X) +
      (C (a ^ (h n * (e n - 1))) * V n E +
        F * V n (C s * (C a + C s⁻¹ * X) ^ e n)) := by
  have hcomp : centerChart n s a = C (s ^ (h n ^ 2)) +
      (C a + C s⁻¹ * X) ^ (h n * (e n - 1)) * V n (C s * (C a + C s⁻¹ * X) ^ e n) := by
    simp [centerChart, centerPolynomial, V, frobeniusSum, sum_comp, mul_comp, pow_comp]
  have hconst : C ((centerPolynomial n s).eval a) = C (s ^ (h n ^ 2)) +
      C (a ^ (h n * (e n - 1))) * V n (C (s * a ^ e n)) := by
    simp [centerPolynomial_eval, V, frobeniusSum]
  rw [hcomp, hconst, hF]
  have hv := congrArg (V n) hE
  rw [V_add, V_add] at hv
  linear_combination C (a ^ (h n * (e n - 1))) * hv

end Suzuki
