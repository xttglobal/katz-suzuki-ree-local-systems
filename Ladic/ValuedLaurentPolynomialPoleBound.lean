/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A Laurent polynomial with value below one at a small nonzero
coordinate is an ordinary polynomial with zero constant coefficient.
This detects pole support using raw polynomial evaluation. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false
variable {K E Γ : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) [hv : v.IsTrivialOn K]

theorem valuedPolynomial_constant_value (w : E) (hw : v w < 1)
    (p : K[X]) (hp : p.coeff 0 ≠ 0) : v (p.aeval w) = 1 := by
  calc
    v (p.aeval w) = v ((monomial 0 (p.coeff 0)).aeval w) := by
      nth_rw 1 [as_sum_range p, map_sum]
      apply Valuation.map_sum_eq_of_lt _ (by simp)
      intro i hi
      have hi0 : i ≠ 0 := by
        simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp hi).2
      simp only [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
        pow_zero, mul_one, hv.eq_one _ hp]
      by_cases hc : p.coeff i = 0
      · simp [hc]
      · rw [hv.eq_one _ hc, one_mul]
        exact pow_lt_one₀ zero_le hw hi0
    _ = 1 := by simp [← C_mul_X_pow_eq_monomial, hv.eq_one _ hp]

theorem valuedLaurentPolynomial_small_is_polynomial (w : E)
    (hw0 : w ≠ 0) (hw : v w < 1) (p : K[X]) (m : ℕ)
    (hs : v (p.aeval w / w ^ m) < 1) :
    ∃ q : K[X], p.aeval w / w ^ m = q.aeval w ∧ q.coeff 0 = 0 := by
  induction m generalizing p with
  | zero =>
    refine ⟨p, by simp, ?_⟩
    by_contra hp
    have he := valuedPolynomial_constant_value v w hw p hp
    simp only [pow_zero, div_one] at hs
    rw [he] at hs
    exact (lt_irrefl (1 : Γ)) hs
  | succ m ih =>
    have hp : p.coeff 0 = 0 := by
      by_contra hp
      have he := valuedPolynomial_constant_value v w hw p hp
      rw [map_div₀, map_pow, he, one_div] at hs
      have hpos : 0 < v w ^ (m + 1) := pow_pos
        (lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero v).mpr hw0))) _
      have hle : 1 ≤ (v w ^ (m + 1))⁻¹ :=
        (one_le_inv₀ hpos).mpr (pow_le_one₀ zero_le hw.le)
      exact (not_lt_of_ge hle) hs
    have he : p.aeval w / w ^ (m + 1) = p.divX.aeval w / w ^ m := by
      have hp' : p = X * p.divX := by
        simpa only [hp, C_0, add_zero] using (X_mul_divX_add p).symm
      nth_rw 1 [hp']
      rw [map_mul, aeval_X]
      field_simp [hw0, pow_succ] <;> ring
    rw [he] at hs
    obtain ⟨q, hq, hq0⟩ := ih p.divX hs
    exact ⟨q, he.trans hq, hq0⟩

theorem valuedLaurentPolynomial_simple_pole (w y : E)
    (hw0 : w ≠ 0) (hw : v w < 1) (p : K[X]) (m : ℕ)
    (hy : y = p.aeval w / w ^ m) (hs : v (y + w⁻¹) < 1) :
    ∃ q : K[X], y = -w⁻¹ + q.aeval w ∧ q.coeff 0 = 0 := by
  let e : K[X] := p * X + X ^ m
  have he : e.aeval w / w ^ (m + 1) = y + w⁻¹ := by
    rw [hy]
    simp only [e, map_add, map_mul, map_pow, aeval_X]
    field_simp [hw0, pow_succ] <;> ring
  have hsmall : v (e.aeval w / w ^ (m + 1)) < 1 := he.symm ▸ hs
  obtain ⟨q, hq, hq0⟩ :=
    valuedLaurentPolynomial_small_is_polynomial v w hw0 hw e (m + 1) hsmall
  refine ⟨q, ?_, hq0⟩
  linear_combination hq - he

end Ladic
