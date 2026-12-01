/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstCenterChart

/-! An exact center for each nonzero finite-field label and each trace-zero
displacement. The corrections are constructed by residue-preserving Hensel lifting.
-/

namespace Suzuki

open Polynomial

variable (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ)

noncomputable def firstExactCenterIntegral (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) : firstValuationRing k n :=
  ⟨firstExactCenter k n hn c z z.ne_zero,
    ((firstValuationRing k n).valuation_le_one_iff _).mp
      (firstExactCenter_unit k n hn c z z.ne_zero).le⟩

theorem firstExactCenterIntegral_residue (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) :
    firstResidueProjection k n (firstExactCenterIntegral k n hn c z) = c z := by
  rw [← firstResidueProjection_constant k n (c z), firstResidueProjection_eq_iff]
  change firstValuation k n (firstExactCenter k n hn c z z.ne_zero - firstConstants k n c z) < 1
  rw [first_bounded_correction_distance k n hn c z z.ne_zero _
    (firstExactCenter_correction k n hn c z z.ne_zero)]
  exact firstValuation_approximate_center_distance_lt_one k n hn c z z.ne_zero

theorem first_cluster_correction_exists (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : SuzukiField n) (ht : V n t = 0) :
    ∃ d : firstValuationRing k n,
      (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot
        (firstExactCenter k n hn c z z.ne_zero +
          (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))⁻¹ * d) ∧
      firstResidueProjection k n d = (c z ^ (e n - 1))⁻¹ * c t := by
  let a := firstExactCenterIntegral k n hn c z
  have hr : (centerPolynomial n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot (a : FirstExtension k n) :=
    firstExactCenter_isRoot k n hn c z z.ne_zero
  obtain ⟨f, hf⟩ := first_root_chart_integral k n a hr
  have hb : c z ^ (e n - 1) ≠ 0 := pow_ne_zero _ ((map_ne_zero c).mpr z.ne_zero)
  have hred : (f.map (firstResidueProjection k n)).IsRoot ((c z ^ (e n - 1))⁻¹ * c t) := by
    rw [first_root_chart_reduction k n a hr f hf]
    change (C ((firstResidueProjection k n a) ^ (h n * (e n - 1))) *
      V n (C ((firstResidueProjection k n a) ^ (e n - 1)) * X)).eval _ = 0
    rw [show firstResidueProjection k n a = c z from firstExactCenterIntegral_residue k n hn c z]
    simp only [eval_mul, eval_C, polynomial_eval_V, eval_X, ← mul_assoc, mul_inv_cancel₀ hb, one_mul,
      ← map_V c, ht, map_zero, mul_zero]
  obtain ⟨d, hd, hdres⟩ := first_hensel_residue k n f _ hred
    (first_root_chart_derivative_unit k n a (firstExactCenter_unit k n hn c z z.ne_zero) f hf)
  refine ⟨d, ?_, hdres⟩
  change (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).eval
    ((a : FirstExtension k n) +
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))⁻¹ * d) = 0
  rw [← centerChart_eval, ← hf]
  change (f.map (algebraMap (firstValuationRing k n) (FirstExtension k n))).eval
    (algebraMap (firstValuationRing k n) (FirstExtension k n) d) = 0
  rw [eval_map_apply, hd, map_zero]

noncomputable def firstClusterCorrection (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) : firstValuationRing k n :=
  (first_cluster_correction_exists k n hn c z t t.property).choose

theorem firstClusterCorrection_residue (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) :
    firstResidueProjection k n (firstClusterCorrection k n hn c z t) =
      (c z ^ (e n - 1))⁻¹ * c t :=
  (first_cluster_correction_exists k n hn c z t t.property).choose_spec.2

noncomputable def firstClusterCenter (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) : FirstExtension k n :=
  firstExactCenter k n hn c z z.ne_zero +
    (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))⁻¹ *
      firstClusterCorrection k n hn c z t

theorem firstClusterCenter_isRoot (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) :
    (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot
      (firstClusterCenter k n hn c z t) :=
  (first_cluster_correction_exists k n hn c z t t.property).choose_spec.1

theorem firstClusterCenter_near_exact (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) :
    firstValuation k n (firstClusterCenter k n hn c z t - firstExactCenter k n hn c z z.ne_zero) < 1 := by
  rw [firstClusterCenter, add_sub_cancel_left, map_mul, map_inv₀]
  apply lt_of_le_of_lt (mul_le_of_le_one_right zero_le
    ((firstValuationRing k n).valuation_le_one (firstClusterCorrection k n hn c z t)))
  exact (inv_lt_one₀ (lt_trans zero_lt_one (firstValuation_s_gt_one k n))).mpr
    (firstValuation_s_gt_one k n)

theorem firstClusterCenter_unit (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) :
    firstValuation k n (firstClusterCenter k n hn c z t) = 1 := by
  have hn' := firstClusterCenter_near_exact k n hn c z t
  rw [← firstExactCenter_unit k n hn c z z.ne_zero] at hn'
  rw [(firstValuation k n).map_eq_of_sub_lt hn', firstExactCenter_unit]

noncomputable def firstClusterCenterIntegral (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) : firstValuationRing k n :=
  ⟨firstClusterCenter k n hn c z t, ((firstValuationRing k n).valuation_le_one_iff _).mp
    (firstClusterCenter_unit k n hn c z t).le⟩

theorem firstClusterCenter_residue (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) :
    firstResidueProjection k n (firstClusterCenterIntegral k n hn c z t) = c z := by
  rw [← firstExactCenterIntegral_residue k n hn c z, firstResidueProjection_eq_iff]
  exact firstClusterCenter_near_exact k n hn c z t

theorem firstClusterCenter_injective (hn : 1 ≤ n) (c : SuzukiField n →+* k) :
    Function.Injective (fun p : (SuzukiField n)ˣ × {t : SuzukiField n // V n t = 0} =>
      firstClusterCenter k n hn c p.1 p.2) := by
  rintro ⟨z, t⟩ ⟨w, u⟩ heq
  have hi : firstClusterCenterIntegral k n hn c z t = firstClusterCenterIntegral k n hn c w u :=
    Subtype.ext heq
  have hz : z = w := by
    apply Units.ext
    apply c.injective
    have hh := congrArg (firstResidueProjection k n) hi
    simpa only [firstClusterCenter_residue] using hh
  subst w
  have hs : (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact (firstValuation k n).ne_zero_iff.mp
      (ne_of_gt (lt_trans zero_lt_one (firstValuation_s_gt_one k n)))
  have hd : firstClusterCorrection k n hn c z t = firstClusterCorrection k n hn c z u := by
    apply Subtype.ext
    exact mul_left_cancel₀ hs (add_left_cancel heq)
  have hh := congrArg (firstResidueProjection k n) hd
  rw [firstClusterCorrection_residue, firstClusterCorrection_residue] at hh
  have hb : (c z ^ (e n - 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ((map_ne_zero c).mpr z.ne_zero))
  have ht : t = u := Subtype.ext (c.injective (mul_left_cancel₀ hb hh))
  subst u
  rfl

end Suzuki
