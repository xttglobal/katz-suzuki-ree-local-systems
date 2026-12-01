/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ValuedWittChart
import Suzuki.ValuedChartLabel

/-! Replace the quadratic chart coefficient by its residue-cluster label,
retaining an explicit polynomial Witt error with positive coefficients.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def wittChartLabelError (n : ℕ) (a z : K) : W₂ K[X] :=
  QError n (C (z ^ (e n - 1)) * X) (C (a ^ (e n - 1) - z ^ (e n - 1)) * X)

noncomputable def wittChartTotalError (n : ℕ) (s a z : K) : W₂ K[X] :=
  wittChartError n s a + wittChartLabelError n a z

theorem wittChart_label_quadratic (n : ℕ) (a z : K) :
    Q n (C (a ^ (e n - 1)) * X) = Q n (C (z ^ (e n - 1)) * X) + wittChartLabelError n a z := by
  have he : C (a ^ (e n - 1)) * (X : K[X]) =
      C (z ^ (e n - 1)) * X + C (a ^ (e n - 1) - z ^ (e n - 1)) * X := by
    rw [map_sub]
    ring
  conv_lhs => rw [he]
  exact Q_add_error n _ _

theorem wittChart_label_coboundary (n : ℕ) (s a z : K) (hs : s ≠ 0)
    (hroot : (centerPolynomial n s).IsRoot a) :
    ∃ b : W₂ K[X], wittChartPhase n s a = W₂.map C (localPhase n s a) +
      Q n (C (z ^ (e n - 1)) * X) + wittChartTotalError n s a z + W₂.artinSchreier b := by
  obtain ⟨b, hb⟩ := wittChart_root_coboundary n s a hs hroot
  refine ⟨b, ?_⟩
  rw [hb, wittChart_label_quadratic n a z, wittChartTotalError]
  abel

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem wittChartLabelError_coefficient_bound {n : ℕ} (hn : 1 ≤ n) (s a z : K)
    (hs : 1 < v s) (hz : v z = 1) (hd : v (a - z) ^ 2 = (v s)⁻¹) :
    WittCoefficientBound v (wittChartLabelError n a z) (v s ^ h n)⁻¹ := by
  have hdiff := valuation_chart_linear_difference_scaled v hn s a z hs hz hd
  have hd₁ : (v s ^ h n)⁻¹ ≤ 1 :=
    (inv_le_one₀ (pow_pos (lt_trans zero_lt_one hs) _)).mpr (one_le_pow₀ hs.le)
  have hy : CoefficientBound v (C (z ^ (e n - 1)) * X) 1 := by
    simpa only [map_pow, hz, one_pow, one_mul] using
      (CoefficientBound.C v (z ^ (e n - 1))).mul (CoefficientBound.X v)
  have ht : CoefficientBound v (C (a ^ (e n - 1) - z ^ (e n - 1)) * X) (v s ^ h n)⁻¹ := by
    simpa only [hdiff, mul_one] using
      (CoefficientBound.C v (a ^ (e n - 1) - z ^ (e n - 1))).mul (CoefficientBound.X v)
  simpa only [wittChartLabelError, one_pow, mul_one] using QError_coefficient_bound v n _ _ 1
    (v s ^ h n)⁻¹ le_rfl hd₁ hy ht

theorem wittChartTotalError_coefficient_bound {n : ℕ} (hn : 1 ≤ n) (s a z : K)
    (hs : 1 < v s) (ha : v a ≤ 1) (hz : v z = 1) (hd : v (a - z) ^ 2 = (v s)⁻¹) :
    WittCoefficientBound v (wittChartTotalError n s a z) (v s ^ (h n - 1))⁻¹ := by
  have hh := wittChartLabelError_coefficient_bound v hn s a z hs hz hd
  have hle : (v s ^ h n)⁻¹ ≤ (v s ^ (h n - 1))⁻¹ :=
    inv_le_inv₀ (pow_pos (lt_trans zero_lt_one hs) _) (pow_pos (lt_trans zero_lt_one hs) _) |>.mpr
      (pow_le_pow_right₀ hs.le (Nat.sub_le _ _))
  exact (wittChartError_coefficient_bound v hn s a hs ha).add (hh.mono hle)
    ((inv_le_one₀ (pow_pos (lt_trans zero_lt_one hs) _)).mpr (one_le_pow₀ hs.le))

theorem wittChartTotalError_coefficient_lt_one {n : ℕ} (hn : 1 ≤ n) (s a z : K)
    (hs : 1 < v s) (ha : v a ≤ 1) (hz : v z = 1) (hd : v (a - z) ^ 2 = (v s)⁻¹)
    (i : Fin 2) (j : ℕ) : v (((wittChartTotalError n s a z).coeff i).coeff j) < 1 := by
  apply (wittChartTotalError_coefficient_bound v hn s a z hs ha hz hd i j).trans_lt
  apply (inv_lt_one₀ (pow_pos (lt_trans zero_lt_one hs) _)).mpr
  exact one_lt_pow₀ hs (by have := h_ge_two hn; omega)

theorem wittChart_label_positive_error {n : ℕ} (hn : 1 ≤ n) (s a z : K)
    (hs : 1 < v s) (ha : v a ≤ 1) (hz : v z = 1) (hd : v (a - z) ^ 2 = (v s)⁻¹)
    (hroot : (centerPolynomial n s).IsRoot a) :
    ∃ b E : W₂ K[X], (∀ i : Fin 2, ∀ j : ℕ, v ((E.coeff i).coeff j) < 1) ∧
      wittChartPhase n s a = W₂.map C (localPhase n s a) +
        Q n (C (z ^ (e n - 1)) * X) + E + W₂.artinSchreier b := by
  obtain ⟨b, hb⟩ := wittChart_label_coboundary n s a z
    (v.ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hs))) hroot
  exact ⟨b, wittChartTotalError n s a z, wittChartTotalError_coefficient_lt_one v hn s a z hs ha hz hd, hb⟩

end Suzuki
