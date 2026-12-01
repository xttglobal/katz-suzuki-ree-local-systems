/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstGalois
import Suzuki.AiryPhase
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Extension

/-! A valuation on the constructed first extension is obtained from a proved
local domination theorem. Its value group is kept intrinsic. In multiplicative
notation we prove `|R|^q=|s|>1`, the normalization-free content of `v(R)=-1/q`.
-/

namespace Suzuki

variable (k : Type*) [Field k] (n : ℕ)

noncomputable def firstIntegralMap : PowerSeries k →+* FirstExtension k n :=
  (algebraMap (LaurentSeries k) (FirstExtension k n)).comp (seriesInclusion k)

noncomputable def firstValuationRing : ValuationSubring (FirstExtension k n) :=
  Classical.choose (IsLocalRing.exists_factor_valuationRing (firstIntegralMap k n))

theorem firstIntegralMap_mem (a : PowerSeries k) :
    firstIntegralMap k n a ∈ firstValuationRing k n :=
  Classical.choose (Classical.choose_spec
    (IsLocalRing.exists_factor_valuationRing (firstIntegralMap k n))) a

noncomputable def firstIntegralLift : PowerSeries k →+* firstValuationRing k n :=
  (firstIntegralMap k n).codRestrict (firstValuationRing k n).toSubring (firstIntegralMap_mem k n)

instance firstIntegralLift_isLocal : IsLocalHom (firstIntegralLift k n) :=
  Classical.choose_spec (Classical.choose_spec
    (IsLocalRing.exists_factor_valuationRing (firstIntegralMap k n)))

noncomputable def firstValuation :
    Valuation (FirstExtension k n) (firstValuationRing k n).ValueGroup :=
  (firstValuationRing k n).valuation

theorem firstValuation_integral (a : PowerSeries k) :
    firstValuation k n (firstIntegralMap k n a) ≤ 1 :=
  (firstValuationRing k n).valuation_le_one (firstIntegralLift k n a)

theorem firstValuation_integral_nonunit (a : PowerSeries k) (ha : ¬ IsUnit a) :
    firstValuation k n (firstIntegralMap k n a) < 1 := by
  have hnot : ¬ IsUnit (firstIntegralLift k n a) := by
    intro hh
    exact ha (IsUnit.of_map (firstIntegralLift k n) a hh)
  have hne := mt ((firstValuationRing k n).valuation_eq_one_iff
    (firstIntegralLift k n a)).mpr hnot
  exact lt_of_le_of_ne (firstValuation_integral k n a) hne

theorem firstValuation_parameter_lt_one :
    firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (localParameter k)) < 1 := by
  apply firstValuation_integral_nonunit k n PowerSeries.X
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
  exact not_isUnit_zero

/-- The constructed valuation restricts to the original X-adic valuation
ring on the base field. -/
theorem firstValuation_base_le_one_iff (x : LaurentSeries k) :
    firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) x) ≤ 1 ↔
      Valued.v x ≤ (1 : WithZero (Multiplicative ℤ)) := by
  constructor
  · intro hxE
    by_contra! hxK
    have hx : x ≠ 0 := by intro hz; simp [hz] at hxK
    have hinv : Valued.v x⁻¹ < (1 : WithZero (Multiplicative ℤ)) :=
      (Valued.v.one_lt_val_iff hx).mp hxK
    obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe k x⁻¹).mp hinv.le
    change seriesInclusion k F = x⁻¹ at hF
    have hnu : ¬ IsUnit F := by
      intro hunit
      obtain ⟨b, hb⟩ := hunit.exists_right_inv
      have hb' := congrArg (seriesInclusion k) hb
      simp only [map_mul, map_one, hF] at hb'
      have hbx : seriesInclusion k b = x := by
        calc
          _ = x * (x⁻¹ * seriesInclusion k b) := by
            rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
          _ = x := by rw [hb', mul_one]
      exact not_le_of_gt hxK ((LaurentSeries.val_le_one_iff_eq_coe k x).mpr ⟨b, hbx⟩)
    have he := firstValuation_integral_nonunit k n F hnu
    change firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (seriesInclusion k F)) < 1 at he
    rw [hF, map_inv₀] at he
    have hmap : algebraMap (LaurentSeries k) (FirstExtension k n) x ≠ 0 :=
      (map_ne_zero _).mpr hx
    exact not_lt_of_ge (((firstValuation k n).val_le_one_iff hmap).mp hxE) he
  · intro hx
    obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe k x).mp hx
    rw [← hF]
    exact firstValuation_integral k n F

instance firstValuation_hasExtension :
    (Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))).HasExtension
      (firstValuation k n) where
  val_isEquiv_comap := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    exact (firstValuation_base_le_one_iff k n x).symm

theorem firstValuation_s_gt_one :
    1 < firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) := by
  rw [localS, map_inv₀, map_inv₀]
  apply (one_lt_inv₀ ?_).mpr (firstValuation_parameter_lt_one k n)
  exact (firstValuation k n).pos_iff.mpr
    ((map_ne_zero (algebraMap (LaurentSeries k) (FirstExtension k n))).mpr (localParameter_ne_zero k))

variable [CharP k 2]

theorem firstValuation_R_gt_one : 1 < firstValuation k n (firstR k n) := by
  by_contra! hh
  have hs : firstValuation k n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) ≤ 1 := by
    rw [← firstR_equation]
    apply (firstValuation k n).map_add_le _ hh
    rw [map_pow]
    exact pow_le_one₀ zero_le hh
  exact not_le_of_gt (firstValuation_s_gt_one k n) hs

theorem firstValuation_R_pow : firstValuation k n (firstR k n) ^ q n =
    firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) := by
  calc
    _ = firstValuation k n (firstR k n ^ q n) := (map_pow _ _ _).symm
    _ = firstValuation k n (firstR k n ^ q n + firstR k n) :=
      ((firstValuation k n).map_add_eq_of_lt_left (by
        rw [map_pow]
        exact lt_self_pow₀ (firstValuation_R_gt_one k n) (q_gt_one n))).symm
    _ = _ := congrArg (firstValuation k n) (firstR_equation k n)

omit [CharP k 2] in
theorem firstValuation_constants (c : SuzukiField n →+* k) (a : SuzukiField n) (ha : a ≠ 0) :
    firstValuation k n (firstConstants k n c a) = 1 := by
  letI : Algebra (SuzukiField n) (FirstExtension k n) := (firstConstants k n c).toAlgebra
  exact FiniteField.valuation_algebraMap_eq_one (firstValuation k n) a ha

noncomputable def firstApproximateOffset (c : SuzukiField n →+* k) (z : SuzukiField n) : FirstExtension k n :=
  firstConstants k n c z * firstR k n + firstConstants k n c z ^ h n * firstR k n ^ (h n ^ 2)

noncomputable def firstApproximateCenter (c : SuzukiField n →+* k) (z : SuzukiField n) : FirstExtension k n :=
  approximateCenter n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))
    (firstConstants k n c z) (firstR k n)

theorem firstValuation_offset (hn : 1 ≤ n) (c : SuzukiField n →+* k) (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n (firstApproximateOffset k n c z) = firstValuation k n (firstR k n) ^ (h n ^ 2) := by
  have h₁ : firstValuation k n (firstConstants k n c z * firstR k n) = firstValuation k n (firstR k n) := by
    rw [map_mul, firstValuation_constants k n c z hz, one_mul]
  have h₂ : firstValuation k n (firstConstants k n c z ^ h n * firstR k n ^ (h n ^ 2)) =
      firstValuation k n (firstR k n) ^ (h n ^ 2) := by
    rw [map_mul, map_pow, map_pow, firstValuation_constants k n c z hz, one_pow, one_mul]
  unfold firstApproximateOffset
  rw [(firstValuation k n).map_add_eq_of_lt_right, h₂]
  rw [h₁, h₂]
  exact lt_self_pow₀ (firstValuation_R_gt_one k n) (by have := h_ge_two hn; nlinarith)

/-- The approximate offset has additive valuation `-1/2` after normalizing `v(s)=-1`. -/
theorem firstValuation_offset_sq (hn : 1 ≤ n) (c : SuzukiField n →+* k) (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n (firstApproximateOffset k n c z) ^ 2 =
      firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) := by
  rw [firstValuation_offset k n hn c z hz, ← pow_mul,
    show h n ^ 2 * 2 = q n by rw [q_eq]; omega, firstValuation_R_pow]

theorem firstValuation_approximate_center_distance (hn : 1 ≤ n)
    (c : SuzukiField n →+* k) (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n (firstApproximateCenter k n c z - firstConstants k n c z) =
      (firstValuation k n (firstR k n) ^ (h n ^ 2))⁻¹ := by
  change firstValuation k n
    (firstConstants k n c z + firstApproximateOffset k n c z /
      algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) - firstConstants k n c z) = _
  rw [add_sub_cancel_left, map_div₀, firstValuation_offset k n hn c z hz, ← firstValuation_R_pow,
    q_eq, Nat.mul_comm 2, pow_mul,
    pow_two (firstValuation k n (firstR k n) ^ (h n ^ 2)), div_mul_eq_div_div]
  have hR : firstValuation k n (firstR k n) ^ (h n ^ 2) ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one (firstValuation_R_gt_one k n)))
  rw [div_self hR, one_div]

theorem firstValuation_approximate_center_distance_sq (hn : 1 ≤ n)
    (c : SuzukiField n →+* k) (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n (firstApproximateCenter k n c z - firstConstants k n c z) ^ 2 =
      (firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)))⁻¹ := by
  rw [firstValuation_approximate_center_distance k n hn c z hz, inv_pow, ← pow_mul,
    show h n ^ 2 * 2 = q n by rw [q_eq]; omega, firstValuation_R_pow]

theorem firstValuation_approximate_center_distance_lt_one (hn : 1 ≤ n)
    (c : SuzukiField n →+* k) (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n (firstApproximateCenter k n c z - firstConstants k n c z) < 1 := by
  rw [firstValuation_approximate_center_distance k n hn c z hz]
  have hh : 1 < firstValuation k n (firstR k n) ^ (h n ^ 2) :=
    one_lt_pow₀ (firstValuation_R_gt_one k n) (pow_pos (h_pos n) 2).ne'
  exact (inv_lt_one₀ (lt_trans zero_lt_one hh)).mpr hh

theorem firstValuation_approximate_center_unit (hn : 1 ≤ n)
    (c : SuzukiField n →+* k) (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n (firstApproximateCenter k n c z) = 1 := by
  have hdecomp : firstApproximateCenter k n c z = firstConstants k n c z +
      (firstApproximateCenter k n c z - firstConstants k n c z) := by ring
  rw [hdecomp, (firstValuation k n).map_add_eq_of_lt_left, firstValuation_constants k n c z hz]
  rw [firstValuation_constants k n c z hz]
  exact firstValuation_approximate_center_distance_lt_one k n hn c z hz

end Suzuki
