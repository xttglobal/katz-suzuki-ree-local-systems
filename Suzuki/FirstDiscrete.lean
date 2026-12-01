/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstValueBasis

/-! The extending valuation is discrete, and the reciprocal root is a
uniformizer. These properties follow from the power-basis value computation.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

omit [CharP k 2] in
theorem firstValuation_uniformizer_value :
    firstValuation k n (firstUniformizer k n) =
      (firstValuation k n (firstR k n))⁻¹ := by
  rw [firstR, map_inv₀, inv_inv]

theorem firstValuation_uniformizer_lt_one :
    firstValuation k n (firstUniformizer k n) < 1 := by
  rw [firstValuation_uniformizer_value]
  exact (inv_lt_one₀ (lt_trans zero_lt_one (firstValuation_R_gt_one k n))).mpr
    (firstValuation_R_gt_one k n)

theorem firstValuation_parameter_uniformizer_pow :
    firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (localParameter k)) =
      firstValuation k n (firstUniformizer k n) ^ q n := by
  rw [firstValuation_uniformizer_value, inv_pow, firstValuation_R_pow,
    localS, map_inv₀, map_inv₀, inv_inv]

noncomputable def firstValueGenerator : (firstValuationRing k n).ValueGroupˣ :=
  Units.mk0 (firstValuation k n (firstUniformizer k n))
    ((map_ne_zero (firstValuation k n)).mpr (firstUniformizer_ne_zero k n))

theorem firstValueGenerator_lt_one : firstValueGenerator k n < 1 :=
  firstValuation_uniformizer_lt_one k n

theorem firstValueGenerator_zpowers_eq_top : Subgroup.zpowers (firstValueGenerator k n) = ⊤ := by
  ext γ
  simp only [Subgroup.mem_top, iff_true]
  obtain ⟨x, hx⟩ := (firstValuationRing k n).valuation_surjective (γ : (firstValuationRing k n).ValueGroup)
  change firstValuation k n x = γ at hx
  have hx₀ : x ≠ 0 := by
    intro h
    exact γ.ne_zero (hx.symm.trans (by rw [h, map_zero]))
  obtain ⟨m, hm⟩ := firstValuation_exists_R_zpow k n x hx₀
  refine Subgroup.mem_zpowers_iff.mpr ⟨-m, ?_⟩
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val]
  change firstValuation k n (firstUniformizer k n) ^ (-m) = _
  rw [firstValuation_uniformizer_value, inv_zpow, zpow_neg, inv_inv]
  exact hm.symm.trans hx

omit [CharP k 2] in
theorem firstValuation_valueGroup_eq_top :
    MonoidWithZeroHom.valueGroup (.ofClass (firstValuation k n)) = ⊤ := by
  ext γ
  simp only [Subgroup.mem_top, iff_true]
  apply MonoidWithZeroHom.mem_valueGroup
  exact (firstValuationRing k n).valuation_surjective γ

instance firstValuation_discrete : (firstValuation k n).IsRankOneDiscrete where
  exists_generator_lt_one' := ⟨firstValueGenerator k n,
    (firstValueGenerator_zpowers_eq_top k n).trans (firstValuation_valueGroup_eq_top k n).symm,
    firstValueGenerator_lt_one k n⟩

theorem firstUniformizer_isUniformizer :
    (firstValuation k n).IsUniformizer (firstUniformizer k n) := by
  have hh := LinearOrderedCommGroup.Subgroup.genLTOne_unique_of_zpowers_eq (firstValueGenerator_lt_one k n)
    (Valuation.IsRankOneDiscrete.generator_lt_one (firstValuation k n))
    ((firstValueGenerator_zpowers_eq_top k n).trans
      ((Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup (firstValuation k n)).trans
        (firstValuation_valueGroup_eq_top k n)).symm)
  exact congrArg Units.val hh

omit [CharP k 2] in
theorem firstValuation_valuationSubring_eq : (firstValuation k n).valuationSubring = firstValuationRing k n :=
  (firstValuationRing k n).valuationSubring_valuation

instance firstValuationRing_discrete : IsDiscreteValuationRing (firstValuationRing k n) := by
  rw [← firstValuation_valuationSubring_eq]
  infer_instance

end Suzuki
