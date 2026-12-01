/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstCenterApproximation
import Suzuki.ValuedCenterChart

/-! Exact centers are lifted inside the constructed first extension. The
integrality of the entire chart and its unit derivative are proved before
applying Hensel's lemma.
-/

namespace Suzuki

open Polynomial IsLocalRing

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

noncomputable def firstResidueProjection : firstValuationRing k n →+* k :=
  (firstResidueEquiv k n).symm.toRingHom.comp (residue (firstValuationRing k n))

theorem firstResidueProjection_surjective : Function.Surjective (firstResidueProjection k n) :=
  (firstResidueEquiv k n).symm.surjective.comp residue_surjective

theorem firstResidueProjection_eq_zero (x : firstValuationRing k n) :
    firstResidueProjection k n x = 0 ↔ x ∈ maximalIdeal (firstValuationRing k n) := by
  change (firstResidueEquiv k n).symm (residue (firstValuationRing k n) x) = 0 ↔ _
  rw [map_eq_zero, residue_eq_zero_iff]

variable [IsAlgClosed k]

theorem first_polynomial_has_root (f : (firstValuationRing k n)[X])
    (hd : ∀ d : firstValuationRing k n,
      firstValuation k n ((f.derivative.eval d : firstValuationRing k n) : FirstExtension k n) = 1) :
    ∃ a : firstValuationRing k n, f.IsRoot a := by
  let φ := firstResidueProjection k n
  have hunit (d : firstValuationRing k n) : IsUnit (f.derivative.eval d) :=
    ((firstValuationRing k n).valuation_eq_one_iff _).mpr (hd d)
  have hdeg : (f.map φ).degree ≠ 0 := by
    intro hzero
    have hz := derivative_of_natDegree_zero (natDegree_eq_of_degree_eq_some hzero)
    have hh := congrArg (fun p : k[X] => p.eval (φ 0)) hz
    rw [derivative_map, eval_map_apply, eval_zero] at hh
    exact ((hunit 0).map φ).ne_zero hh
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map φ) hdeg
  obtain ⟨d, hdres⟩ := firstResidueProjection_surjective k n r
  have hval : firstValuation k n ((f.eval d : firstValuationRing k n) : FirstExtension k n) < 1 := by
    apply ((firstValuationRing k n).valuation_lt_one_iff _).mp
    apply (firstResidueProjection_eq_zero k n _).mp
    have hh : (f.map φ).eval (φ d) = 0 := by rw [hdres]; exact hr
    rwa [eval_map_apply] at hh
  obtain ⟨a, ha, _⟩ := first_hensel k n f d hval (hd d)
  exact ⟨a, ha⟩

theorem first_exact_center_exists (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : SuzukiField n) (hz : z ≠ 0) :
    ∃ a : FirstExtension k n,
      (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot a ∧
      firstValuation k n
        (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) * (a - firstApproximateCenter k n c z)) ≤ 1 := by
  let s := algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)
  let a₀ := firstApproximateCenter k n c z
  let ι := algebraMap (firstValuationRing k n) (FirstExtension k n)
  have hs : 1 < firstValuation k n s := firstValuation_s_gt_one k n
  have hs₀ : s ≠ 0 := (firstValuation k n).ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hs))
  have ha₀ : firstValuation k n a₀ = 1 := firstValuation_approximate_center_unit k n hn c z hz
  have hp : CoefficientBound (firstValuation k n) (centerChart n s a₀) 1 :=
    centerChart_coefficient_integral (firstValuation k n) n s a₀ hs ha₀.le
      (first_center_approximate_integral k n hn c z hz)
  obtain ⟨f, hf⟩ : ∃ f : (firstValuationRing k n)[X], f.map ι = centerChart n s a₀ := by
    apply (lifts_iff_set_range _).mp
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, ((firstValuationRing k n).valuation_le_one_iff _).mp (hp i)⟩, rfl⟩
  have hd : ∀ d : firstValuationRing k n,
      firstValuation k n ((f.derivative.eval d : firstValuationRing k n) : FirstExtension k n) = 1 := by
    intro d
    have he : ι (f.derivative.eval d) = (centerChart n s a₀).derivative.eval (ι d) := by
      rw [← hf, derivative_map, eval_map_apply]
    rw [show ((f.derivative.eval d : firstValuationRing k n) : FirstExtension k n) = ι (f.derivative.eval d) from rfl, he]
    exact centerChart_derivative_unit (firstValuation k n) n s a₀ (ι d) hs ha₀
      ((firstValuationRing k n).valuation_le_one d)
  obtain ⟨d, hdroot⟩ := first_polynomial_has_root k n f hd
  refine ⟨a₀ + s⁻¹ * (d : FirstExtension k n), ?_, ?_⟩
  · change (centerPolynomial n s).eval (a₀ + s⁻¹ * (d : FirstExtension k n)) = 0
    rw [← centerChart_eval, ← hf]
    change (f.map ι).eval (ι d) = 0
    rw [eval_map_apply, hdroot, map_zero]
  · change firstValuation k n (s * (a₀ + s⁻¹ * (d : FirstExtension k n) - a₀)) ≤ 1
    rw [add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hs₀, one_mul]
    exact (firstValuationRing k n).valuation_le_one d

omit [IsAlgClosed k] in
theorem first_bounded_correction_distance (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : SuzukiField n) (hz : z ≠ 0) (a : FirstExtension k n)
    (ha : firstValuation k n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) * (a - firstApproximateCenter k n c z)) ≤ 1) :
    firstValuation k n (a - firstConstants k n c z) =
      firstValuation k n (firstApproximateCenter k n c z - firstConstants k n c z) := by
  let s := algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)
  let a₀ := firstApproximateCenter k n c z
  let z₀ := firstConstants k n c z
  have hs : 1 < firstValuation k n s := firstValuation_s_gt_one k n
  have hs₀ : s ≠ 0 := (firstValuation k n).ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hs))
  have hbound : firstValuation k n (a - a₀) ≤ (firstValuation k n s)⁻¹ := by
    calc
      _ = firstValuation k n (s⁻¹ * (s * (a - a₀))) := by rw [← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]
      _ = (firstValuation k n s)⁻¹ * firstValuation k n (s * (a - a₀)) := by rw [map_mul, map_inv₀]
      _ ≤ (firstValuation k n s)⁻¹ := mul_le_of_le_one_right zero_le ha
  have hρ : firstValuation k n (a₀ - z₀) < 1 := firstValuation_approximate_center_distance_lt_one k n hn c z hz
  have hρpos : 0 < firstValuation k n (a₀ - z₀) := by
    rw [firstValuation_approximate_center_distance k n hn c z hz]
    exact inv_pos.mpr (pow_pos (lt_trans zero_lt_one (firstValuation_R_gt_one k n)) _)
  have hsq := firstValuation_approximate_center_distance_sq k n hn c z hz
  have hstrict : firstValuation k n (a - a₀) < firstValuation k n (a₀ - z₀) := by
    apply hbound.trans_lt
    rw [← hsq, pow_two]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hρ hρpos
  have heq : a - z₀ = (a - a₀) + (a₀ - z₀) := by ring
  change firstValuation k n (a - z₀) = _
  rw [heq]
  exact (firstValuation k n).map_add_eq_of_lt_right hstrict

noncomputable def firstExactCenter (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : SuzukiField n) (hz : z ≠ 0) : FirstExtension k n :=
  (first_exact_center_exists k n hn c z hz).choose

theorem firstExactCenter_isRoot (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : SuzukiField n) (hz : z ≠ 0) :
    (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot
      (firstExactCenter k n hn c z hz) :=
  (first_exact_center_exists k n hn c z hz).choose_spec.1

theorem firstExactCenter_correction (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) *
        (firstExactCenter k n hn c z hz - firstApproximateCenter k n c z)) ≤ 1 :=
  (first_exact_center_exists k n hn c z hz).choose_spec.2

theorem firstExactCenter_distance_sq (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n (firstExactCenter k n hn c z hz - firstConstants k n c z) ^ 2 =
      (firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)))⁻¹ := by
  rw [first_bounded_correction_distance k n hn c z hz _ (firstExactCenter_correction k n hn c z hz)]
  exact firstValuation_approximate_center_distance_sq k n hn c z hz

theorem firstExactCenter_unit (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n (firstExactCenter k n hn c z hz) = 1 := by
  have hd : firstValuation k n (firstExactCenter k n hn c z hz - firstConstants k n c z) <
      firstValuation k n (firstConstants k n c z) := by
    rw [first_bounded_correction_distance k n hn c z hz _ (firstExactCenter_correction k n hn c z hz),
      firstValuation_constants k n c z hz]
    exact firstValuation_approximate_center_distance_lt_one k n hn c z hz
  rw [(firstValuation k n).map_eq_of_sub_lt hd, firstValuation_constants k n c z hz]

end Suzuki
