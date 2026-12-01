/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentAuxiliaryValues
public import Ladic.ValuationPowerIndependence

@[expose] public section

namespace Ree.LaurentTower

open scoped WithZero

noncomputable def auxiliaryPole (n : ℕ) : Extension n := (auxiliaryRatio n)⁻¹

theorem auxiliaryPole_value_q (n : ℕ) :
    valuation n (auxiliaryPole n) ^ q n = valuation n (coordinates n).R := by
  rw [auxiliaryPole, map_inv₀, inv_pow, auxiliaryRatio_value_pow, inv_inv]

theorem auxiliaryPole_value_gt_one (n : ℕ) : 1 < valuation n (auxiliaryPole n) := by
  by_contra! hh
  have hp := pow_le_one₀ (n := q n) zero_le hh
  rw [auxiliaryPole_value_q] at hp
  exact not_le_of_gt (R_value n).1 hp

theorem auxiliaryPole_value_power (n : ℕ) :
    valuation n (auxiliaryPole n) ^ (q n ^ 2 * (q n - 1)) =
      valuation n (algebraMap (Base n) (Extension n) (quotient n)) := by
  rw [pow_two, pow_mul, pow_mul, auxiliaryPole_value_q, (R_value n).2, (pole_value n).2]

theorem base_value_exists_quotient_zpow (n : ℕ) (b : Base n) (hb : b ≠ 0) :
    ∃ k : ℤ, valuation n (algebraMap (Base n) (Extension n) b) =
      valuation n (algebraMap (Base n) (Extension n) (quotient n)) ^ k := by
  let k : ℤ := WithZero.log (baseValuation n b)
  have hT : baseValuation n (quotient n) = WithZero.exp (1 : ℤ) := by
    change Valued.v (HahnSeries.single (-1) (1 : Constants n)) = _
    rw [LaurentSeries.valuation_single_zpow]
    norm_num
  have he : baseValuation n b = baseValuation n ((quotient n) ^ k) := by
    rw [map_zpow₀, hT, ← WithZero.exp_zsmul]
    simpa [k] using
      (WithZero.exp_log ((map_ne_zero (baseValuation n)).mpr hb)).symm
  have hv := (Valuation.HasExtension.val_map_eq_iff (baseValuation n) (valuation n)
    b ((quotient n) ^ k)).mpr he
  exact ⟨k, by simpa only [map_zpow₀] using hv⟩

theorem wild_degree_lower_bound (n : ℕ) :
    q n ^ 2 * (q n - 1) ≤ Module.finrank (Base n) (Extension n) := by
  apply Ladic.finrank_ge_of_valuation_powers (valuation n) (auxiliaryPole n)
    (q n ^ 2 * (q n - 1)) (auxiliaryPole_value_gt_one n)
  intro b hb
  obtain ⟨k, hk⟩ := base_value_exists_quotient_zpow n b hb
  refine ⟨k, ?_⟩
  calc
    _ = valuation n (algebraMap (Base n) (Extension n) (quotient n)) ^ k := hk
    _ = _ := by rw [← auxiliaryPole_value_power n, ← zpow_natCast, ← zpow_mul]

end Ree.LaurentTower
