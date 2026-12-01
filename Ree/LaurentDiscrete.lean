/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentPowerBasis
public import Mathlib.RingTheory.Valuation.Discrete.Basic

@[expose] public section

/-! Discreteness of the constructed extending valuation, with the explicit
uniformizer w6/w8. No discrete or ramification hypothesis is assumed. -/

namespace Ree.LaurentTower

noncomputable def uniformizer (n : ℕ) : Extension n := (fullPole n)⁻¹

theorem uniformizer_ne_zero (n : ℕ) : uniformizer n ≠ 0 := by
  apply inv_ne_zero
  intro he
  have hh := fullPole_value_gt_one n
  rw [he, map_zero] at hh
  exact not_lt_of_ge zero_le hh

theorem uniformizer_value (n : ℕ) :
    valuation n (uniformizer n) = (valuation n (fullPole n))⁻¹ := map_inv₀ _ _

theorem uniformizer_value_lt_one (n : ℕ) : valuation n (uniformizer n) < 1 := by
  rw [uniformizer_value]
  exact (inv_lt_one₀ (zero_lt_one.trans (fullPole_value_gt_one n))).mpr (fullPole_value_gt_one n)

noncomputable def valueGenerator (n : ℕ) : (valuationRing n).ValueGroupˣ :=
  Units.mk0 (valuation n (uniformizer n)) ((map_ne_zero _).mpr (uniformizer_ne_zero n))

theorem valueGenerator_zpowers_eq_top (n : ℕ) :
    Subgroup.zpowers (valueGenerator n) = ⊤ := by
  ext γ
  simp only [Subgroup.mem_top, iff_true]
  obtain ⟨x, hx⟩ := (valuationRing n).valuation_surjective (γ : (valuationRing n).ValueGroup)
  change valuation n x = γ at hx
  have hx₀ : x ≠ 0 := by
    intro he
    exact γ.ne_zero (hx.symm.trans (by rw [he, map_zero]))
  obtain ⟨k, hk⟩ := valuation_exists_fullPole_zpow n x hx₀
  refine Subgroup.mem_zpowers_iff.mpr ⟨-k, ?_⟩
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val]
  change valuation n (uniformizer n) ^ (-k) = _
  rw [uniformizer_value, inv_zpow, zpow_neg, inv_inv]
  exact hk.symm.trans hx

theorem valuation_valueGroup_eq_top (n : ℕ) :
    MonoidWithZeroHom.valueGroup (.ofClass (valuation n)) = ⊤ := by
  ext γ
  simp only [Subgroup.mem_top, iff_true]
  apply MonoidWithZeroHom.mem_valueGroup
  exact (valuationRing n).valuation_surjective γ

instance valuation_discrete (n : ℕ) : (valuation n).IsRankOneDiscrete where
  exists_generator_lt_one' := ⟨valueGenerator n,
    (valueGenerator_zpowers_eq_top n).trans (valuation_valueGroup_eq_top n).symm,
    uniformizer_value_lt_one n⟩

theorem uniformizer_isUniformizer (n : ℕ) : (valuation n).IsUniformizer (uniformizer n) := by
  have hh := LinearOrderedCommGroup.Subgroup.genLTOne_unique_of_zpowers_eq
    (show valueGenerator n < 1 from uniformizer_value_lt_one n)
    (Valuation.IsRankOneDiscrete.generator_lt_one (valuation n))
    ((valueGenerator_zpowers_eq_top n).trans
      ((Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup (valuation n)).trans
        (valuation_valueGroup_eq_top n)).symm)
  exact congrArg Units.val hh

theorem valuation_valuationSubring_eq (n : ℕ) :
    (valuation n).valuationSubring = valuationRing n :=
  (valuationRing n).valuationSubring_valuation

instance valuationRing_discrete (n : ℕ) : IsDiscreteValuationRing (valuationRing n) := by
  rw [← valuation_valuationSubring_eq]
  infer_instance

theorem parameter_uniformizer_power (n : ℕ) :
    valuation n (algebraMap (Base n) (Extension n) (parameter n)) =
      valuation n (uniformizer n) ^ (q n ^ 3 * (q n - 1)) := by
  rw [uniformizer_value, inv_pow, fullPole_value_power,
    ← map_inv₀, ← map_inv₀, quotient_inverse]

end Ree.LaurentTower
