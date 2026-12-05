/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiChart

/-! # Separation of the Suzuki discs, and the cusp coordinate on other discs

* `outerCenter_separation_secondValuation`, `outerShift_gt_one`: for `j ≠ k`, the shift
  `β = (c_j − c_k)/r` between two selected outer discs (`outerShift`) has `|β| > 1`.
* `gaussShift_inverse`: if `|β| > 1`, then `β + w` is a unit of the completed
  Gauss algebra `K⟨w⟩` and its inverse has norm `< 1`.

On the chart of the disc `j`, the coordinate of the disc `k` is `w_k = β + w_j`,
so `s = 1/w_k` lies in the maximal ideal of `O⟨w_j⟩`: the disc `j` maps into
the infinity chart of the component model of `k`, onto the cusp. -/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

section Gauss
variable {L : Type} [Field L] (v : Valuation L NNReal)

theorem gaussEmbedding_norm_C (b : L) : ‖polynomialUnitGaussEmbedding v (C b)‖ = (v b : ℝ) := by
  rw [polynomialUnitGaussEmbedding_norm, gaussNorm_C]
  rfl

/-- **Inverse of a shifted coordinate.** -/
theorem gaussShift_inverse (β : L) (hβ : 1 < v β) :
    ∃ g : unitGaussCompletion v,
      g * polynomialUnitGaussEmbedding v (C β + X) = 1 ∧ ‖g‖ < 1 := by
  have hβ0 : β ≠ 0 := by
    intro h; rw [h, map_zero] at hβ; exact absurd hβ (not_lt.mpr zero_le_one)
  let E := polynomialUnitGaussEmbedding v
  let t : unitGaussCompletion v := -E (C β⁻¹ * X)
  have ht : ‖t‖ < 1 := by
    rw [norm_neg, polynomialUnitGaussEmbedding_norm_lt_one_iff]
    intro i
    rw [coeff_C_mul_X]
    split_ifs
    · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hβ
    · rw [map_zero]; exact zero_lt_one
  let u := Units.oneSub t ht
  have hu : (u : unitGaussCompletion v) = 1 - t := rfl
  have hsplit : E (C β + X) = E (C β) * (1 - t) := by
    rw [sub_neg_eq_add, mul_add, mul_one, ← map_mul, ← map_add, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hβ0, C_1, one_mul]
  have hnorm1 : ‖(1 : unitGaussCompletion v) - t‖ = 1 := by
    have hna := unitGaussCompletion_norm_nonarchimedean v
    have h1 := unitGaussCoordinateNorm_one v
    apply le_antisymm
    · have := hna 1 (-t)
      rw [norm_neg, h1] at this
      rw [sub_eq_add_neg]
      exact this.trans (max_le le_rfl ht.le)
    · have := hna (1 - t) t
      rw [sub_add_cancel, h1] at this
      rcases le_max_iff.mp this with h | h
      · exact h
      · exact absurd h (not_le.mpr ht)
  have hinv : ‖((u⁻¹ : (unitGaussCompletion v)ˣ) : unitGaussCompletion v)‖ = 1 := by
    have h := congrArg norm (Units.inv_mul u)
    rw [Suzuki.ChartImage.unitGauss_norm_mul, hu, hnorm1, mul_one,
      unitGaussCoordinateNorm_one v] at h
    exact h
  refine ⟨((u⁻¹ : (unitGaussCompletion v)ˣ) : unitGaussCompletion v) * E (C β⁻¹), ?_, ?_⟩
  · rw [hsplit, mul_assoc, ← mul_assoc (E (C β⁻¹)), ← map_mul, ← C_mul, inv_mul_cancel₀ hβ0, C_1,
      map_one, one_mul, ← hu, Units.inv_mul]
  · rw [Suzuki.ChartImage.unitGauss_norm_mul, hinv, one_mul, gaussEmbedding_norm_C, map_inv₀]
    exact_mod_cast inv_lt_one_of_one_lt₀ hβ

end Gauss

section Separation
variable (n : ℕ) (hn : 1 ≤ n)

local notation "M" => OuterChartField n

/-- Distinct selected outer centres are far apart at the descended scale. -/
theorem outerCenter_separation_secondValuation {j k : (SuzukiField n)ˣ} (hne : j ≠ k) :
    1 < secondValuation GeometricConstants n ((secondParameterUnit n : M) *
      (algebraMap _ M (selectedOuterCenter n hn j) - algebraMap _ M (selectedOuterCenter n hn k))) := by
  by_contra! hle
  have hd := selectedOuterDiscs_disjoint n hn (secondValuation GeometricConstants n) hne
  have hs : (secondParameterUnit n : M) = algebraMap (FirstExtension GeometricConstants n) M
      (algebraMap (LaurentSeries GeometricConstants) _ (localS GeometricConstants)) := by
    change secondS GeometricConstants n = _
    rw [secondS, IsScalarTower.algebraMap_apply (LaurentSeries GeometricConstants)
      (FirstExtension GeometricConstants n) (SecondExtension GeometricConstants n)]
  have h1 : algebraMap _ M (selectedOuterCenter n hn j) ∈
      selectedOuterDisc n hn (secondValuation GeometricConstants n) j := by
    change secondValuation GeometricConstants n (_ * (_ - _)) ≤ 1
    rw [sub_self, mul_zero, map_zero]; exact zero_le_one
  have h2 : algebraMap _ M (selectedOuterCenter n hn j) ∈
      selectedOuterDisc n hn (secondValuation GeometricConstants n) k := by
    change secondValuation GeometricConstants n (_ * (_ - _)) ≤ 1
    rw [← hs]; exact hle
  exact Set.disjoint_left.mp hd h1 h2

variable [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)

/-- The shift between two selected discs, in the geometric field. -/
def outerShift (j k : (SuzukiField n)ˣ) : Ω :=
  (outerGeometricCentre n hn j - outerGeometricCentre n hn k) * ((outerGeometricScale n : Ωˣ) : Ω)⁻¹

include extendsValue in
theorem outerShift_gt_one {j k : (SuzukiField n)ˣ} (hne : j ≠ k) :
    1 < w (outerShift n hn j k) := by
  let ι := algebraMap M Ω
  let σ : M := secondParameterUnit n
  have hσ : σ ≠ 0 := (secondParameterUnit n).ne_zero
  have heq : outerShift n hn j k = ι (σ * (algebraMap _ M (selectedOuterCenter n hn j) -
      algebraMap _ M (selectedOuterCenter n hn k))) := by
    simp only [outerShift, outerGeometricCentre, outerChartCentre, outerGeometricScale, outerChartScale,
      Units.coe_map, MonoidHom.coe_coe, Units.val_pow_eq_pow_val]
    change (ι _ - ι _) * (ι (σ ^ h n))⁻¹ = _
    rw [← map_sub, ← map_inv₀, ← map_mul]
    congr 1
    rw [← mul_sub, pow_succ]
    field_simp
    ring
  rw [heq, extendsValue]
  have h := outerCenter_separation_secondValuation n hn hne
  have hequiv := Ladic.discreteRealValuation_isEquiv (secondValuation GeometricConstants n)
  by_contra! hle
  have := (hequiv.le_one_iff_le_one).mpr hle
  exact absurd h (not_lt.mpr this)

end Separation

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.gaussShift_inverse
#print axioms Suzuki.ComponentModel.outerShift_gt_one
