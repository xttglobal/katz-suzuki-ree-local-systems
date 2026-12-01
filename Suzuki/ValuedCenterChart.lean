/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.CenterChartAlgebra
import Suzuki.PolynomialValuationBounds

/-! The translated center polynomial is integral whenever its constant
term is integral. Its derivative is a unit throughout the bounded chart.
-/

namespace Suzuki

open Polynomial

variable {K Γ : Type*} [Field K] [CharP K 2] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

theorem centerChart_error_small (n : ℕ) (s a : K)
    (hs : 1 < v s) (ha : v a ≤ 1) :
    ∀ i, v ((centerChart n s a - C ((centerPolynomial n s).eval a) -
      C (a ^ (h n * (e n - 1))) * V n (C (a ^ (e n - 1)) * X)).coeff i) < 1 := by
  letI : CharP v.integer 2 := v.integer.subtype.charP Subtype.val_injective 2
  have hs₀ : s ≠ 0 := v.ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hs))
  have hsval : v s ≠ 0 := v.ne_zero_iff.mpr hs₀
  have hu : v s⁻¹ ≤ 1 := by rw [map_inv₀]; exact (inv_lt_one₀ (lt_trans zero_lt_one hs)).mpr hs |>.le
  let a₀ : v.integer := ⟨a, ha⟩
  let u₀ : v.integer := ⟨s⁻¹, hu⟩
  obtain ⟨E, hE⟩ := chart_input_integral_error v.integer.subtype n a₀ u₀ (inv_ne_zero hs₀)
  obtain ⟨F, hF⟩ := integral_exterior_error n a₀ u₀
  have hF' := congrArg (Polynomial.map v.integer.subtype) hF
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, map_pow] at hF'
  let ε : K[X] := C (s⁻¹ ^ (2 * h n - 1)) * E.map v.integer.subtype
  let η : K[X] := C (s⁻¹ ^ q n) * F.map v.integer.subtype
  have hE' : C s * (C a + C s⁻¹ * X) ^ e n = C (s * a ^ e n) + C (a ^ (e n - 1)) * X + ε := by
    simpa only [a₀, u₀, Subring.coe_subtype, inv_inv] using hE
  have hF'' : (C a + C s⁻¹ * X) ^ (h n * (e n - 1)) = C (a ^ (h n * (e n - 1))) + η := by
    simpa only [a₀, u₀, Subring.coe_subtype, η, C_pow] using hF'
  have hε : CoefficientBound v ε (v s⁻¹ ^ (2 * h n - 1)) := by
    simpa only [ε, map_pow, mul_one] using
      (CoefficientBound.C v (s⁻¹ ^ (2 * h n - 1))).mul (CoefficientBound.map_integral v E)
  have hη : CoefficientBound v η (v s⁻¹ ^ q n) := by
    simpa only [η, map_pow, mul_one] using
      (CoefficientBound.C v (s⁻¹ ^ q n)).mul (CoefficientBound.map_integral v F)
  have hCa (m : ℕ) : CoefficientBound v (C (a ^ m)) 1 :=
    (CoefficientBound.C v _).mono (by rw [map_pow]; exact pow_le_one₀ zero_le ha)
  have hX : CoefficientBound v (C a + C s⁻¹ * X) 1 := by
    apply ((CoefficientBound.C v a).mono ha).add
    simpa only [one_mul] using ((CoefficientBound.C v s⁻¹).mono hu).mul (CoefficientBound.X v)
  have hY : CoefficientBound v (C s * (C a + C s⁻¹ * X) ^ e n) (v s) := by
    simpa only [one_pow, mul_one] using (CoefficientBound.C v s).mul (hX.pow (e n))
  have hepslt : v s⁻¹ ^ (2 * h n - 1) < 1 := by
    apply pow_lt_one₀ zero_le _ (by have := h_pos n; omega)
    rw [map_inv₀]
    exact (inv_lt_one₀ (lt_trans zero_lt_one hs)).mpr hs
  have hsmall₁ := (hCa (h n * (e n - 1))).mul (hε.V_small hepslt.le n)
  have hsmall₂ := hη.mul (hY.V_large hs.le n)
  have hg₂ : v s⁻¹ ^ q n * v s ^ (h n ^ 2) < 1 := by
    rw [map_inv₀, inv_pow, q_eq, pow_mul', pow_two (v s ^ (h n ^ 2)), mul_inv_rev,
      mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsval), mul_one]
    apply (inv_lt_one₀ (pow_pos (lt_trans zero_lt_one hs) _)).mpr
    exact one_lt_pow₀ hs (by have := h_pos n; positivity)
  intro i
  rw [centerChart_error_identity n s a ε η hE' hF'']
  have heq (x y z : K[X]) : x + y + z - x - y = z := by ring
  rw [heq, coeff_add]
  apply v.map_add_lt
  · exact (hsmall₁ i).trans_lt (by simpa only [one_mul] using hepslt)
  · exact (hsmall₂ i).trans_lt hg₂

theorem centerChart_coefficient_integral (n : ℕ) (s a : K)
    (hs : 1 < v s) (ha : v a ≤ 1) (hc : v ((centerPolynomial n s).eval a) ≤ 1) :
    CoefficientBound v (centerChart n s a) 1 := by
  have hCa (m : ℕ) : CoefficientBound v (C (a ^ m)) 1 :=
    (CoefficientBound.C v _).mono (by rw [map_pow]; exact pow_le_one₀ zero_le ha)
  have hb : CoefficientBound v (C (a ^ (e n - 1)) * X) 1 := by
    simpa only [one_mul] using (hCa (e n - 1)).mul (CoefficientBound.X v)
  have hmain : CoefficientBound v (C (a ^ (h n * (e n - 1))) * V n (C (a ^ (e n - 1)) * X)) 1 := by
    simpa only [one_mul] using (hCa (h n * (e n - 1))).mul (hb.V_small le_rfl n)
  have hsmall : CoefficientBound v (centerChart n s a - C ((centerPolynomial n s).eval a) -
      C (a ^ (h n * (e n - 1))) * V n (C (a ^ (e n - 1)) * X)) 1 :=
    fun i => (centerChart_error_small v n s a hs ha i).le
  have hh := (((CoefficientBound.C v _).mono hc).add hmain).add hsmall
  have heq (x y z : K[X]) : x + y + (z - x - y) = z := by ring
  rwa [heq] at hh

theorem centerChart_derivative_unit (n : ℕ) (s a d : K)
    (hs : 1 < v s) (ha : v a = 1) (hd : v d ≤ 1) :
    v ((centerChart n s a).derivative.eval d) = 1 := by
  have hs₀ : s ≠ 0 := v.ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hs))
  rw [centerChart_derivative n s a hs₀]
  simp only [eval_pow, eval_add, eval_C, eval_mul, eval_X, map_pow]
  have hud : v (s⁻¹ * d) < v a := by
    rw [ha, map_mul, map_inv₀]
    apply lt_of_le_of_lt (mul_le_of_le_one_right zero_le hd)
    exact (inv_lt_one₀ (lt_trans zero_lt_one hs)).mpr hs
  rw [v.map_add_eq_of_lt_left hud, ha, one_pow]

end Suzuki
