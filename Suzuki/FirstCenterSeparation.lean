/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstCenterSplitting

/-! Exact centers cannot differ by a correction of positive valuation in
the bounded coordinate. This follows from the proved exhaustion of the roots.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

omit [CharP k 2] in
theorem first_scaled_small (x : FirstExtension k n)
    (hx : firstValuation k n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) * x) < 1) :
    firstValuation k n x < 1 := by
  let s := algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)
  have heq : x = s⁻¹ * (s * x) := by rw [← mul_assoc, inv_mul_cancel₀ (first_s_ne_zero k n), one_mul]
  rw [heq, map_mul, map_inv₀]
  apply lt_of_le_of_lt (mul_le_of_le_one_right zero_le hx.le)
  exact (inv_lt_one₀ (lt_trans zero_lt_one (firstValuation_s_gt_one k n))).mpr
    (firstValuation_s_gt_one k n)

variable [IsAlgClosed k]

theorem firstClusterCenter_scaled_difference (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t u : {t : SuzukiField n // V n t = 0}) :
    algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) *
      (firstClusterCenter k n hn c z t - firstClusterCenter k n hn c z u) =
      (firstClusterCorrection k n hn c z t : FirstExtension k n) - firstClusterCorrection k n hn c z u := by
  simp only [firstClusterCenter, add_sub_add_left_eq_sub, ← mul_sub, ← mul_assoc,
    mul_inv_cancel₀ (first_s_ne_zero k n), one_mul]

theorem first_center_eq_of_scaled_small (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (a b : FirstExtension k n)
    (ha : (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot a)
    (hb : (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot b)
    (hab : firstValuation k n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) * (a - b)) < 1) : a = b := by
  obtain ⟨⟨z, t⟩, rfl⟩ := first_center_roots_exhausted k n hn c a ha
  obtain ⟨⟨w, u⟩, rfl⟩ := first_center_roots_exhausted k n hn c b hb
  have hnear := first_scaled_small k n _ hab
  have hres := (firstResidueProjection_eq_iff k n (firstClusterCenterIntegral k n hn c z t)
    (firstClusterCenterIntegral k n hn c w u)).mpr hnear
  rw [firstClusterCenter_residue, firstClusterCenter_residue] at hres
  have hz : z = w := Units.ext (c.injective hres)
  subst w
  rw [firstClusterCenter_scaled_difference] at hab
  have hd := (firstResidueProjection_eq_iff k n (firstClusterCorrection k n hn c z t)
    (firstClusterCorrection k n hn c z u)).mpr hab
  rw [firstClusterCorrection_residue, firstClusterCorrection_residue] at hd
  have hB : (c z ^ (e n - 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ((map_ne_zero c).mpr z.ne_zero))
  have ht : t = u := Subtype.ext (c.injective (mul_left_cancel₀ hB hd))
  rw [ht]

theorem first_center_correction_at_label (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (a : FirstExtension k n)
    (ha : (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot a)
    (hz : firstValuation k n (a - firstConstants k n c z) < 1) :
    firstValuation k n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) *
        (a - firstApproximateCenter k n c z)) ≤ 1 := by
  obtain ⟨⟨w, t⟩, rfl⟩ := first_center_roots_exhausted k n hn c a ha
  have hw := firstClusterCenter_label_unique k n hn c w z t hz
  subst w
  exact firstClusterCenter_correction k n hn c z t

end Suzuki
