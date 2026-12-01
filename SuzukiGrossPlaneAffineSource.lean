/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneSeriesSource
import Suzuki.AdditiveFieldBasics

/-! The fibers of the Borel function are exactly the affine orbits in
the first plane coordinate. At the wild place its reciprocal is the
constructed power series in the lower uniformizer. -/
noncomputable section
namespace Suzuki.GrossPlane
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable (n : ℕ) {L : Type*} [Field L] [CharP L 2]

theorem affine_of_same_borel (c : SuzukiField n →+* L) (x y : L) (hx : x ^ q n + x ≠ 0)
    (hsame : (y ^ q n + y) ^ (q n - 1) = (x ^ q n + x) ^ (q n - 1)) :
    ∃ (η : (SuzukiField n)ˣ) (a : SuzukiField n), y = c η * x + c a := by
  let z := (y ^ q n + y) / (x ^ q n + x)
  have hz : z ^ (q n - 1) = 1 := by rw [div_pow,hsame,div_self (pow_ne_zero _ hx)]
  have hq := q_gt_one n
  have hzq : z ^ q n = z := by
    conv_lhs => rw [show q n = (q n - 1) + 1 by omega,pow_succ,hz,one_mul]
  obtain ⟨η,hη⟩ := fixed_q_mem_constants n c z hzq
  have hη₀ : η ≠ 0 := by
    rintro rfl
    rw [←hη,map_zero,zero_pow (by omega)] at hz
    exact zero_ne_one hz
  have heq : y ^ q n + y = c η * (x ^ q n + x) := (eq_div_iff hx).mp hη |>.symm
  have ha : (y + c η * x) ^ q n = y + c η * x := by
    rw [add_pow_q,mul_pow,←map_pow,field_pow_q]
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) heq
  obtain ⟨a,ha'⟩ := fixed_q_mem_constants n c _ ha
  exact ⟨Units.mk0 η hη₀,a,by rw [ha']; simp [add_left_comm,CharTwo.add_self_eq_zero]⟩

section Branch
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) [Algebra F L]

omit [CharP L 2] in
/-- Evaluation at the marked wild place gives a particular Borel coordinate
in the Laurent base itself, before choosing a local automorphism. -/
theorem evaluated_borel_reciprocal (j : FieldModel n →+* L)
    (evalT : j (quotientCoordinate n) = algebraMap F L (localS k))
    (bounded : ∀ a : PowerSeries k, v (algebraMap F L (seriesInclusion k a)) ≤ 1)
    (hw : v (algebraMap F L (localParameter k)) < 1)
    (hB : 1 < v (j (borelCoordinate n))) :
    (j (borelCoordinate n))⁻¹ = algebraMap F L (seriesInclusion k (borelSeries n)) := by
  let w := algebraMap F L (localParameter k)
  let x := j (borelCoordinate n)
  have hwt : (j (quotientCoordinate n))⁻¹ = w := by rw [evalT,localS,map_inv₀,inv_inv]
  have hx : x ≠ 0 := by intro h; change 1 < v x at hB; simp [h] at hB
  have ht := reciprocal_equation n x hx (j (quotientCoordinate n)) (by
    simp [quotientCoordinate,dicksonNumerator,x]) ((map_ne_zero _).mpr (by
      intro h; rw [h,map_zero,inv_zero] at hwt
      exact ((map_ne_zero _).mpr (localParameter_ne_zero k)) hwt.symm))
  rw [hwt] at ht
  apply borel_unique_at_pole n v w hw
  · rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hB.le
  · exact bounded _
  · exact ht
  · have eq := congrArg ((algebraMap F L).comp (seriesInclusion k)) (borelSeries_equation («k» := k) n)
    simpa [w,localParameter,reverseNumerator] using eq

theorem evaluated_affine (j : FieldModel n →+* L) (c : SuzukiField n →+* L)
    (evalT : j (quotientCoordinate n) = algebraMap F L (localS k))
    (bounded : ∀ a : PowerSeries k, v (algebraMap F L (seriesInclusion k a)) ≤ 1)
    (hw : v (algebraMap F L (localParameter k)) < 1)
    (hB : 1 < v (j (borelCoordinate n))) (σ : L ≃ₐ[F] L) :
    ∃ (η : (SuzukiField n)ˣ) (a : SuzukiField n), σ (j (R n)) = c η * j (R n) + c a := by
  have h := evaluated_borel_reciprocal n v j evalT bounded hw hB
  have hfix : σ (j (borelCoordinate n)) = j (borelCoordinate n) := by
    apply inv_injective
    rw [←map_inv₀,h,σ.commutes]
  apply affine_of_same_borel n c
  · intro hz
    have hq := q_gt_one n
    have hb : j (borelCoordinate n) = 0 := by
      simp only [borelCoordinate,map_pow,map_add,hz,zero_pow (by omega : q n - 1 ≠ 0)]
    rw [hb,map_zero] at hB
    exact (not_lt_of_ge zero_le) hB
  · simpa only [borelCoordinate,map_pow,map_add] using hfix

end Branch
end Suzuki.GrossPlane
