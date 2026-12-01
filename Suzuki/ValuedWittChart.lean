/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittChartAlgebra

/-! Every coefficient of both coordinates of the nonlinear stationary
chart error has strictly positive valuation. The quadratic chart phase
is retained in the resulting polynomial Witt identity.
-/

namespace Suzuki

open Polynomial

variable {K Γ : Type*} [Field K] [CharP K 2] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

theorem wittChartInputError_coefficient_bound (n : ℕ) (s a : K)
    (hs : 1 < v s) (ha : v a ≤ 1) :
    CoefficientBound v (wittChartInputError n s a) (v s ^ (2 * h n - 1))⁻¹ := by
  letI : CharP v.integer 2 := v.integer.subtype.charP Subtype.val_injective 2
  have hs₀ : s ≠ 0 := v.ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hs))
  have hu : v s⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact ((inv_lt_one₀ (lt_trans zero_lt_one hs)).mpr hs).le
  let a₀ : v.integer := ⟨a, ha⟩
  let u₀ : v.integer := ⟨s⁻¹, hu⟩
  obtain ⟨E, hE⟩ := chart_input_integral_error v.integer.subtype n a₀ u₀ (inv_ne_zero hs₀)
  have he : wittChartInput n s a = wittChartLinearInput n s a +
      C (s⁻¹ ^ (2 * h n - 1)) * E.map v.integer.subtype := by
    simpa only [wittChartInput, wittChartLinearInput, a₀, u₀, Subring.coe_subtype, inv_inv] using hE
  have he' : wittChartInputError n s a = C (s⁻¹ ^ (2 * h n - 1)) * E.map v.integer.subtype := by
    rw [wittChartInputError, he]
    ring
  rw [he']
  simpa only [map_pow, map_inv₀, inv_pow, mul_one] using
    (CoefficientBound.C v (s⁻¹ ^ (2 * h n - 1))).mul (CoefficientBound.map_integral v E)

omit [CharP K 2] in
theorem wittChartLinearInput_coefficient_bound (n : ℕ) (s a : K)
    (hs : 1 ≤ v s) (ha : v a ≤ 1) :
    CoefficientBound v (wittChartLinearInput n s a) (v s) := by
  have hy : v (s * a ^ e n) ≤ v s := by
    rw [map_mul, map_pow]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le ha (n := e n)) (zero_le : 0 ≤ v s)
  have hb : CoefficientBound v (C (a ^ (e n - 1)) * X) 1 := by
    have hc : v (a ^ (e n - 1)) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le ha
    simpa only [one_mul] using ((CoefficientBound.C v _).mono hc).mul (CoefficientBound.X v)
  exact ((CoefficientBound.C v _).mono hy).add (hb.mono hs)

theorem wittChartError_coefficient_bound {n : ℕ} (hn : 1 ≤ n) (s a : K)
    (hs : 1 < v s) (ha : v a ≤ 1) :
    WittCoefficientBound v (wittChartError n s a) (v s ^ (h n - 1))⁻¹ := by
  have hgpos : 0 < v s := lt_trans zero_lt_one hs
  have hd : (v s ^ (2 * h n - 1))⁻¹ ≤ 1 :=
    (inv_le_one₀ (pow_pos hgpos _)).mpr (one_le_pow₀ hs.le)
  have hh := QError_coefficient_bound v n (wittChartLinearInput n s a) (wittChartInputError n s a)
    (v s) (v s ^ (2 * h n - 1))⁻¹ hs.le hd
    (wittChartLinearInput_coefficient_bound v n s a hs.le ha)
    (wittChartInputError_coefficient_bound v n s a hs ha)
  have he : (v s ^ (2 * h n - 1))⁻¹ * v s ^ h n = (v s ^ (h n - 1))⁻¹ := by
    rw [show 2 * h n - 1 = (h n - 1) + h n by have := h_ge_two hn; omega,
      pow_add, mul_inv_rev, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hgpos.ne'), one_mul]
  rw [he] at hh
  exact hh

theorem wittChartError_coefficient_lt_one {n : ℕ} (hn : 1 ≤ n) (s a : K)
    (hs : 1 < v s) (ha : v a ≤ 1) (i : Fin 2) (j : ℕ) :
    v (((wittChartError n s a).coeff i).coeff j) < 1 := by
  apply (wittChartError_coefficient_bound v hn s a hs ha i j).trans_lt
  apply (inv_lt_one₀ (pow_pos (lt_trans zero_lt_one hs) _)).mpr
  exact one_lt_pow₀ hs (by have := h_ge_two hn; omega)

theorem wittChart_root_positive_error {n : ℕ} (hn : 1 ≤ n) (s a : K)
    (hs : 1 < v s) (ha : v a ≤ 1) (hroot : (centerPolynomial n s).IsRoot a) :
    ∃ b E : W₂ K[X],
      (∀ i : Fin 2, ∀ j : ℕ, v ((E.coeff i).coeff j) < 1) ∧
      wittChartPhase n s a = W₂.map C (localPhase n s a) +
        Q n (C (a ^ (e n - 1)) * X) + E + W₂.artinSchreier b := by
  obtain ⟨b, hb⟩ := wittChart_root_coboundary n s a
    (v.ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hs))) hroot
  exact ⟨b, wittChartError n s a, wittChartError_coefficient_lt_one v hn s a hs ha, hb⟩

end Suzuki
