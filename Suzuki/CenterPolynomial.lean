/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.TracePolynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Separable

/-! The exact critical-center polynomial of Supplement C1, §1, constructed
over a characteristic-two coefficient field.
-/

namespace Suzuki

open Polynomial

variable {k : Type*} [CommRing k] [CharP k 2]

theorem derivative_frobeniusSum_succ (m : ℕ) (f : k[X]) :
    derivative (frobeniusSum (m + 1) f) = derivative f := by
  induction m with
  | zero => simp [frobeniusSum]
  | succ m ih =>
    rw [frobeniusSum_succ, derivative_add, ih]
    simp [derivative_pow, Nat.cast_pow, CharTwo.two_eq_zero]

theorem derivative_V (n : ℕ) (f : k[X]) : derivative (V n f) = derivative f :=
  derivative_frobeniusSum_succ _ _

omit [CharP k 2] in
theorem eval_V (n : ℕ) (f : k[X]) (a : k) : (V n f).eval a = V n (f.eval a) := by
  simp [V, frobeniusSum, eval_finsetSum]

omit [CharP k 2] in
theorem V_zero (n : ℕ) : V n (0 : k) = 0 := by
  simp [V, frobeniusSum]

theorem center_exponent_cast_zero (n : ℕ) : ((h n * (e n - 1) : ℕ) : k) = 0 := by
  rw [center_exponent]
  simp [q, CharTwo.two_eq_zero]

theorem e_cast_one (n : ℕ) : (e n : k) = 1 := by
  rw [e_eq]
  simp [CharTwo.two_eq_zero]

/-- `C(a) = s^(h²) + a^(h(e-1)) V(s*a^e)`. -/
noncomputable def centerPolynomial (n : ℕ) (s : k) : k[X] :=
  C (s ^ (h n ^ 2)) + X ^ (h n * (e n - 1)) * V n (C s * X ^ e n)

omit [CharP k 2] in
theorem centerPolynomial_eval (n : ℕ) (s a : k) :
    (centerPolynomial n s).eval a = s ^ (h n ^ 2) + a ^ (h n * (e n - 1)) * V n (s * a ^ e n) := by
  simp [centerPolynomial, eval_V]

omit [CharP k 2] in
theorem centerPolynomial_eval_zero (n : ℕ) (s : k) :
    (centerPolynomial n s).eval 0 = s ^ (h n ^ 2) := by
  rw [centerPolynomial_eval]
  simp [zero_pow (e_pos n).ne', V_zero]

theorem centerPolynomial_derivative (n : ℕ) (s : k) :
    derivative (centerPolynomial n s) = C s * X ^ (h n * (e n - 1) + e n - 1) := by
  simp only [centerPolynomial, derivative_add, derivative_C, derivative_mul,
    derivative_X_pow, center_exponent_cast_zero, C_0, zero_mul, derivative_V,
    zero_add, e_cast_one, C_1, one_mul]
  rw [show h n * (e n - 1) + e n - 1 = h n * (e n - 1) + (e n - 1) by
    have := e_pos n; omega, pow_add]
  ring

section Degree

variable [IsDomain k]

omit [CharP k 2] in
theorem frobeniusSum_X_degree (m : ℕ) :
    (frobeniusSum (m + 1) (X : k[X])).natDegree = 2 ^ m ∧
      (frobeniusSum (m + 1) (X : k[X])).Monic := by
  induction m with
  | zero => simp [frobeniusSum]
  | succ m ih =>
    rw [frobeniusSum_succ]
    have hlt : (frobeniusSum (m + 1) (X : k[X])).natDegree < (X ^ (2 ^ (m + 1)) : k[X]).natDegree := by
      rw [ih.1, natDegree_X_pow, pow_succ]
      have : 0 < 2 ^ m := by positivity
      omega
    exact ⟨(natDegree_add_eq_right_of_natDegree_lt hlt).trans (natDegree_X_pow _),
      (monic_X_pow _).add_of_right (degree_lt_degree hlt)⟩

omit [CharP k 2] in
theorem V_X_natDegree (n : ℕ) : (V n (X : k[X])).natDegree = h n ^ 2 := by
  rw [V, (frobeniusSum_X_degree (k := k) (2 * n)).1]
  simp [h, pow_mul, Nat.mul_comm]

omit [CharP k 2] in
theorem V_X_monic (n : ℕ) : (V n (X : k[X])).Monic :=
  (frobeniusSum_X_degree (k := k) (2 * n)).2

omit [CharP k 2] [IsDomain k] in
theorem V_comp (n : ℕ) (f : k[X]) : (V n (X : k[X])).comp f = V n f := by
  simp [V, frobeniusSum, sum_comp]

omit [CharP k 2] in
theorem centerPolynomial_natDegree (n : ℕ) (s : k) (hs : s ≠ 0) :
    (centerPolynomial n s).natDegree = h n * D n := by
  have hV : (V n (C s * X ^ e n)).natDegree = h n ^ 2 * e n := by
    rw [← V_comp, natDegree_comp, V_X_natDegree, natDegree_C_mul hs, natDegree_X_pow]
  have hVpos : 0 < (V n (C s * X ^ e n)).natDegree := by
    rw [hV]
    exact Nat.mul_pos (pow_pos (h_pos n) _) (e_pos n)
  have hVne : V n (C s * X ^ e n) ≠ 0 := ne_zero_of_natDegree_gt hVpos
  have hd : (X ^ (h n * (e n - 1)) * V n (C s * X ^ e n)).natDegree = h n * D n := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hVne, natDegree_X_pow, hV]
    rw [Nat.mul_comm (h n ^ 2), center_degree]
  rw [centerPolynomial, natDegree_add_eq_right_of_natDegree_lt, hd]
  rw [natDegree_C, natDegree_mul (pow_ne_zero _ X_ne_zero) hVne, natDegree_X_pow]
  omega

end Degree

section Field

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem centerPolynomial_root_ne_zero (n : ℕ) (s a : K) (hs : s ≠ 0)
    (ha : (centerPolynomial n s).IsRoot a) : a ≠ 0 := by
  intro hz
  rw [IsRoot, hz, centerPolynomial_eval_zero] at ha
  exact pow_ne_zero _ hs ha

theorem centerPolynomial_derivative_ne_zero_at_root (n : ℕ) (s a : K) (hs : s ≠ 0)
    (ha : (centerPolynomial n s).IsRoot a) : (derivative (centerPolynomial n s)).eval a ≠ 0 := by
  rw [centerPolynomial_derivative, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_ne_zero hs (pow_ne_zero _ (centerPolynomial_root_ne_zero n s a hs ha))

/-- A Bézout proof of separability, independent of the existence of roots in
the coefficient field. -/
theorem centerPolynomial_separable (n : ℕ) (s : K) (hs : s ≠ 0) :
    (centerPolynomial n s).Separable := by
  let f := centerPolynomial n s
  have hc : f.coeff 0 = s ^ (h n ^ 2) := by
    rw [coeff_zero_eq_eval_zero, centerPolynomial_eval_zero]
  have hp := X_mul_divX_add f
  rw [hc] at hp
  have hx : IsCoprime f X := by
    refine ⟨C ((s ^ (h n ^ 2))⁻¹), -C ((s ^ (h n ^ 2))⁻¹) * f.divX, ?_⟩
    calc
      _ = C ((s ^ (h n ^ 2))⁻¹) * (f - X * f.divX) := by ring
      _ = C ((s ^ (h n ^ 2))⁻¹) * C (s ^ (h n ^ 2)) := by
        congr 1
        linear_combination -hp
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ (pow_ne_zero _ hs), C_1]
  have hsC : IsCoprime f (C s) := by
    refine ⟨0, C s⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hs, C_1]
  rw [separable_def, centerPolynomial_derivative]
  exact hsC.mul_right hx.pow_right

end Field
end Suzuki
