/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ReeInvolutionDenominatorUnit
import Ree.TowerInvolutionCurve
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! Coordinate-valuative exclusion of Weyl poles away from the zero
parameter fibre. These statements hold for every valued solution, and
never unpack a normalized curve ring or a stalk. -/
noncomputable section
namespace Ree.CoordinateChange
set_option autoImplicit false
variable {K Γ : Type*} [Field K] [CharP K 3]
  [LinearOrderedCommGroupWithZero Γ]

theorem valued_lang_bound (v : Valuation K Γ) (m : ℕ) (hm : 1 < m)
    (a : K) (ha : v (a ^ m - a) ≤ 1) : v a ≤ 1 := by
  by_contra! hgt
  have he : v (a ^ m - a) = v a ^ m := by
    rw [v.map_sub_eq_of_lt_left, map_pow]
    rw [map_pow]
    exact lt_self_pow₀ hgt hm
  rw [he] at ha
  exact (not_le_of_gt (one_lt_pow₀ hgt (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm)))) ha

theorem valuedRee_coordinates_le_one (v : Valuation K Γ) (n : ℕ)
    (S : K) (x : Coordinates K) (hx : IsSolution n S x) (hS : v S ≤ 1) :
    v x.R ≤ 1 ∧ v x.U ≤ 1 ∧ v x.V ≤ 1 := by
  have hR : v x.R ≤ 1 := valued_lang_bound v (q n) (q_gt_one n) x.R (by
    change v (lang n x.R) ≤ 1
    rw [hx.1]
    exact hS)
  have hU : v x.U ≤ 1 := valued_lang_bound v (q n) (q_gt_one n) x.U (by
    rw [show x.U ^ q n - x.U = x.R ^ h n * S from hx.2.1, map_mul, map_pow]
    exact mul_le_one₀ (pow_le_one₀ zero_le hR) zero_le hS)
  have hV : v x.V ≤ 1 := valued_lang_bound v (q n) (q_gt_one n) x.V (by
    rw [show x.V ^ q n - x.V = x.R ^ (2 * h n) * S from hx.2.2, map_mul, map_pow]
    exact mul_le_one₀ (pow_le_one₀ zero_le hR) zero_le hS)
  exact ⟨hR, hU, hV⟩

theorem valuedRee_denominator_eq_one (v : Valuation K Γ) (n : ℕ)
    (S : K) (x : Coordinates K) (hx : IsSolution n S x) (hS : v S = 1) :
    v (auxiliary₈ n x) = 1 := by
  have hb := valuedRee_coordinates_le_one v n S x hx hS.le
  let s : v.valuationSubring := ⟨S, hS.le⟩
  let r : v.valuationSubring := ⟨x.R, hb.1⟩
  let u : v.valuationSubring := ⟨x.U, hb.2.1⟩
  let t : v.valuationSubring := ⟨x.V, hb.2.2⟩
  letI : CharP v.valuationSubring 3 :=
    v.valuationSubring.subtype.charP Subtype.val_injective 3
  have hs : IsUnit s := (Valuation.valuationSubring.integers v).isUnit_of_one' hS
  have hd : IsUnit (reeInvolutionDenominator n r u t) := by
    apply reeInvolutionDenominator_isUnit n s r u t
    · exact Subtype.ext hx.1
    · exact Subtype.ext hx.2.1
    · exact Subtype.ext hx.2.2
    · exact hs
  have he := (Valuation.valuationSubring.integers v).one_of_isUnit hd
  change v (v.valuationSubring.subtype (reeInvolutionDenominator n r u t)) = 1 at he
  have hm := reeInvolutionDenominator_map v.valuationSubring.subtype n r u t
  have haux : reeInvolutionDenominator n x.R x.U x.V = auxiliary₈ n x :=
    reeInvolutionDenominator_eq_auxiliary₈ n S x hx
  exact (congrArg v (hm.trans haux)).symm.trans he

theorem valuedRee_weyl_parameter_le_one (v : Valuation K Γ) (n : ℕ)
    (S : K) (x : Coordinates K) (hx : IsSolution n S x) (hS : v S = 1) :
    v (lang n (involutionCoordinates n x).R) ≤ 1 := by
  have hb := valuedRee_coordinates_le_one v n S x hx hS.le
  let A := v.valuationSubring
  have hR : x.R ∈ A := hb.1
  have hU : x.U ∈ A := hb.2.1
  have hV : x.V ∈ A := hb.2.2
  have h1 : auxiliary₁ n x ∈ A :=
    A.sub_mem (A.toSubring.mul_mem (A.pow_mem hR _) hR) (A.pow_mem hU _)
  have h2 : auxiliary₂ n x ∈ A :=
    A.sub_mem (A.toSubring.mul_mem hR (A.pow_mem hU _)) (A.pow_mem hV _)
  have h3 : auxiliary₃ n x ∈ A :=
    A.sub_mem (A.toSubring.mul_mem hR (A.pow_mem hV _)) (A.pow_mem h1 _)
  have h4 : auxiliary₄ n x ∈ A :=
    A.sub_mem (A.toSubring.mul_mem hR (A.pow_mem h2 _))
      (A.toSubring.mul_mem hU (A.pow_mem h1 _))
  have hauxV : auxiliaryV n x ∈ A :=
    A.sub_mem (A.toSubring.mul_mem hR (A.pow_mem h3 _))
      (A.toSubring.mul_mem hV (A.pow_mem h1 _))
  have h6 : auxiliary₆ n x ∈ A :=
    A.toSubring.add_mem (A.sub_mem (A.pow_mem hauxV _) (A.pow_mem h2 _))
      (A.toSubring.mul_mem hR (A.pow_mem h4 _))
  have hwR : v (involutionCoordinates n x).R ≤ 1 := by
    change v (auxiliary₆ n x / auxiliary₈ n x) ≤ 1
    rw [map_div₀, valuedRee_denominator_eq_one v n S x hx hS, div_one]
    exact h6
  apply v.map_sub_le
  · rw [map_pow]
    exact pow_le_one₀ zero_le hwR
  · exact hwR

end Ree.CoordinateChange
