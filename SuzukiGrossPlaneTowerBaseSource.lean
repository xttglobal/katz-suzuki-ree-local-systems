/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTameBaseSource
import SuzukiGrossPlaneReparameterizationSource

/-! The completed rational quotient acts on the explicit second tower
through its Borel fixed field. The Laurent parameter goes to the
reciprocal of the specified global rational function. -/
noncomputable section
namespace Suzuki.GrossPlane
open IntermediateField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ)
local notation "M" => SecondExtension k n
local notation "B" => TameBaseField k n (geometricFiniteEmbedding n)

private def tamePowerToFixed : F →+* B where
  toFun x := ⟨tamePowerEmbedding k n x,tamePower_fixed k n (geometricFiniteEmbedding n) x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_mul' x y := Subtype.ext (map_mul _ x y)

def tamePowerEquiv : F ≃+* B := RingEquiv.ofBijective (tamePowerToFixed n) ⟨(tamePowerToFixed n).injective,by
  intro y
  have hy : (y : F) ∈ (tamePowerEmbedding k n).fieldRange := by
    rw [tamePower_range k n (geometricFiniteEmbedding n)]
    exact y.property
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,Subtype.ext hx⟩⟩

def completedBaseEquiv : F ≃+* B :=
  (borelLaurentEquiv n).symm.toRingEquiv.trans (tamePowerEquiv n)

theorem completedBaseEquiv_val (z : F) : (completedBaseEquiv n z : F) =
    tamePowerEmbedding k n ((borelLaurentEquiv n).symm z) := rfl

local instance : Algebra k (FirstExtension k n) := firstConstantsAlgebra n
private def laurentIntoTower : F →ₐ[k] M where
  __ := algebraMap F M
  commutes' a := (IsScalarTower.algebraMap_apply F (FirstExtension k n) M (algebraMap k F a)).trans
    (IsScalarTower.algebraMap_apply k (FirstExtension k n) M a).symm

def completedBaseMap : F →ₐ[k] M :=
  (laurentIntoTower n).comp
    ((tamePowerEmbedding k n).comp (borelLaurentEquiv n).symm.toAlgHom)

theorem completedBaseMap_apply (u : F) :
    completedBaseMap n u = algebraMap F M (tamePowerEmbedding k n ((borelLaurentEquiv n).symm u)) := rfl

theorem toTower_borel : toTower n (borelCoordinate n) =
    algebraMap F M ((localS k) ^ (q n - 1)) := by
  rw [borelCoordinate,map_pow,map_add,map_pow,toTower_R,secondR_equation,map_pow]
  rfl

theorem tamePower_parameter : tamePowerEmbedding k n (localParameter k) =
    localParameter k ^ (q n - 1) := by
  rw [localParameter_eq_single]
  apply Ree.RigidityLaurent.powerChart_parameter

theorem completedBaseMap_coordinate : completedBaseMap n (localS k) = toTower n (quotientCoordinate n) := by
  let t := toTower n (quotientCoordinate n)
  let x := toTower n (borelCoordinate n)
  let f := (algebraMap F M).comp (tamePowerEmbedding k n).toRingHom
  have hx : x ≠ 0 := by
    change toTower n (borelCoordinate n) ≠ 0
    rw [toTower_borel]
    exact (map_ne_zero _).mpr (pow_ne_zero _ (localS_ne_zero k))
  have hinv : f (localParameter k) = x⁻¹ := by
    change algebraMap F M (tamePowerEmbedding k n (localParameter k)) = (toTower n (borelCoordinate n))⁻¹
    rw [tamePower_parameter,toTower_borel,localS,inv_pow,map_inv₀,inv_inv]
  have tform : t = x * reverseNumerator n x⁻¹ ^ e n := by
    change toTower n (quotientCoordinate n) = _
    have ht : toTower n (quotientCoordinate n) = dicksonNumerator n x ^ e n / x ^ (q n ^ 2) := by
      simp [quotientCoordinate,dicksonNumerator,x]
    rw [ht,←reverse_formula n x hx,mul_pow,←pow_mul,coxeter_product,pow_succ]
    field_simp
  have uform : x⁻¹ = completedBaseMap n (localParameter k) * reverseNumerator n x⁻¹ ^ e n := by
    have h := congrArg f (inverse_parameter_relation («k» := GeometricConstants) n)
    simp only [map_mul,map_pow,reverseNumerator,map_add,map_one,hinv] at h
    exact h
  change completedBaseMap n (localParameter k)⁻¹ = t
  rw [map_inv₀,tform]
  have hp : completedBaseMap n (localParameter k) ≠ 0 := (map_ne_zero _).mpr (localParameter_ne_zero k)
  apply (mul_right_cancel₀ hp)
  rw [inv_mul_cancel₀ hp]
  calc
    1 = x * x⁻¹ := (mul_inv_cancel₀ hx).symm
    _ = _ := by conv_lhs => rhs; rw [uform]
                ring

theorem completedBase_integral (a : PowerSeries k) :
    integerValuation n (completedBaseMap n (seriesInclusion k a)) ≤ 1 := by
  have h : (borelLaurentEquiv n).symm (seriesInclusion k a) =
      seriesInclusion k ((borelSeriesEquiv n).symm a) := by
    apply (borelLaurentEquiv n).injective
    rw [AlgEquiv.apply_symm_apply,borelLaurentEquiv_series,AlgEquiv.apply_symm_apply]
  rw [completedBaseMap_apply,h,tamePowerEmbedding,power_series]
  let b := PowerSeries.expand (q n - 1) (by have := q_gt_one n; omega : q n - 1 ≠ 0)
    ((borelSeriesEquiv n).symm a)
  let v := secondValuation k n
  have h₁ := (firstValuation_base_le_one_iff k n (seriesInclusion k b)).mpr (integral_series_valuation k b)
  have h₂ : v (algebraMap F M (seriesInclusion k b)) ≤ 1 := by
    have h₁' : firstValuation k n (algebraMap F (FirstExtension k n) (seriesInclusion k b)) ≤
        firstValuation k n 1 := by simpa using h₁
    rw [IsScalarTower.algebraMap_apply F (FirstExtension k n) M]
    simpa only [map_one] using (Valuation.HasExtension.val_map_le_iff (firstValuation k n) (secondValuation k n)
      (algebraMap F (FirstExtension k n) (seriesInclusion k b)) 1).mpr h₁'
  have h₃ := (v.restrict_le_one_iff).mpr h₂
  exact (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono v).monotone h₃ |>.trans_eq
    (map_one _)

end Suzuki.GrossPlane
