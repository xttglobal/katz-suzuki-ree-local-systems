/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondGalois
import Suzuki.FirstDiscrete
import Suzuki.ValuationExtensionConstruction
import Suzuki.TowerAuxiliary

/-! A valuation on the second field extending the proved first valuation.
Exact pole orders of the auxiliary functions produce a candidate
uniformizer; discreteness and the uniformizer assertion are proved later.
-/

namespace Suzuki

theorem valuation_additive_equation {L Γ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (n : ℕ) (x t : L)
    (he : x ^ q n + x = t) (ht : 1 < v t) : 1 < v x ∧ v x ^ q n = v t := by
  have hx : 1 < v x := by
    by_contra! hh
    have hle : v (x ^ q n + x) ≤ 1 :=
      v.map_add_le (by rw [map_pow]; exact pow_le_one₀ zero_le hh) hh
    rw [he] at hle
    exact not_le_of_gt ht hle
  refine ⟨hx, ?_⟩
  rw [← he, v.map_add_eq_of_lt_left, map_pow]
  rw [map_pow]
  exact lt_self_pow₀ hx (q_gt_one n)

variable (k : Type*) [Field k] (n : ℕ)

noncomputable abbrev secondValuationRing : ValuationSubring (SecondExtension k n) :=
  extensionValuationRing (firstValuationRing k n) (SecondExtension k n)

noncomputable abbrev secondValuation : Valuation (SecondExtension k n) (secondValuationRing k n).ValueGroup :=
  extensionValuation (firstValuationRing k n) (SecondExtension k n)

instance secondValuation_hasExtension : (firstValuation k n).HasExtension (secondValuation k n) :=
  extensionValuation_hasExtension (firstValuationRing k n) (SecondExtension k n)

variable [CharP k 2]

theorem secondValuation_R_gt_one : 1 < secondValuation k n (secondR k n) := by
  simpa only [map_one, secondR] using
    (Valuation.HasExtension.val_map_lt_iff (firstValuation k n) (secondValuation k n) 1 (firstR k n)).mpr
      (by simpa only [map_one] using firstValuation_R_gt_one k n)

theorem secondValuation_R_pow : secondValuation k n (secondR k n) ^ q n = secondValuation k n (secondS k n) := by
  rw [← secondR_equation, (secondValuation k n).map_add_eq_of_lt_left, map_pow]
  rw [map_pow]
  exact lt_self_pow₀ (secondValuation_R_gt_one k n) (q_gt_one n)

theorem secondValuation_Z :
    1 < secondValuation k n (secondZ k n) ∧
    secondValuation k n (secondZ k n) ^ q n = secondValuation k n (secondR k n) ^ (q n + h n) := by
  have hp : secondValuation k n (secondR k n ^ h n * secondS k n) =
      secondValuation k n (secondR k n) ^ (q n + h n) := by
    rw [map_mul, map_pow, ← secondValuation_R_pow, ← pow_add, Nat.add_comm]
  have he := valuation_additive_equation (secondValuation k n) n (secondZ k n) _ (secondZ_equation k n)
    (by rw [hp]; exact one_lt_pow₀ (secondValuation_R_gt_one k n) (by have := q_gt_one n; omega))
  exact ⟨he.1, he.2.trans hp⟩

noncomputable def secondAuxiliaryA : SecondExtension k n := towerAuxiliaryA n (secondR k n) (secondZ k n)

noncomputable def secondAuxiliaryB : SecondExtension k n := towerAuxiliaryB n (secondR k n) (secondZ k n)

theorem secondAuxiliaryA_equation :
    secondAuxiliaryA k n ^ q n + secondAuxiliaryA k n = secondR k n ^ (2 * h n) * secondS k n :=
  towerAuxiliaryA_equation n _ _ _ (secondR_equation k n) (secondZ_equation k n)

theorem secondAuxiliaryB_equation :
    secondAuxiliaryB k n ^ q n + secondAuxiliaryB k n = secondZ k n ^ (2 * h n) * secondS k n :=
  towerAuxiliaryB_equation n _ _ _ (secondR_equation k n) (secondZ_equation k n)

theorem secondValuation_A :
    1 < secondValuation k n (secondAuxiliaryA k n) ∧
    secondValuation k n (secondAuxiliaryA k n) ^ q n = secondValuation k n (secondR k n) ^ (q n + 2 * h n) := by
  have hp : secondValuation k n (secondR k n ^ (2 * h n) * secondS k n) =
      secondValuation k n (secondR k n) ^ (q n + 2 * h n) := by
    rw [map_mul, map_pow, ← secondValuation_R_pow, ← pow_add, Nat.add_comm]
  have he := valuation_additive_equation (secondValuation k n) n (secondAuxiliaryA k n) _ (secondAuxiliaryA_equation k n)
    (by rw [hp]; exact one_lt_pow₀ (secondValuation_R_gt_one k n) (by have := q_gt_one n; omega))
  exact ⟨he.1, he.2.trans hp⟩

theorem secondValuation_Z_twice_h :
    secondValuation k n (secondZ k n) ^ (2 * h n) = secondValuation k n (secondR k n) ^ (2 * h n + 1) := by
  apply (pow_left_inj₀ zero_le zero_le (h_pos n).ne').mp
  rw [← pow_mul, ← pow_mul, show 2 * h n * h n = q n by rw [q_eq]; ring,
    (secondValuation_Z k n).2]
  congr 1
  rw [q_eq]
  ring

theorem secondValuation_B :
    1 < secondValuation k n (secondAuxiliaryB k n) ∧
    secondValuation k n (secondAuxiliaryB k n) ^ q n =
      secondValuation k n (secondR k n) ^ (q n + 2 * h n + 1) := by
  have hp : secondValuation k n (secondZ k n ^ (2 * h n) * secondS k n) =
      secondValuation k n (secondR k n) ^ (q n + 2 * h n + 1) := by
    rw [map_mul, map_pow, secondValuation_Z_twice_h, ← secondValuation_R_pow, ← pow_add]
    congr 1
    omega
  have he := valuation_additive_equation (secondValuation k n) n (secondAuxiliaryB k n) _ (secondAuxiliaryB_equation k n)
    (by rw [hp]; exact one_lt_pow₀ (secondValuation_R_gt_one k n) (by omega))
  exact ⟨he.1, he.2.trans hp⟩

noncomputable def secondUniformizer : SecondExtension k n := secondAuxiliaryA k n / secondAuxiliaryB k n

theorem secondValuation_uniformizer_pow :
    secondValuation k n (secondUniformizer k n) ^ q n = (secondValuation k n (secondR k n))⁻¹ := by
  rw [secondUniformizer, map_div₀, div_pow, (secondValuation_A k n).2, (secondValuation_B k n).2,
    pow_succ, div_mul_eq_div_div,
    div_self (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one (secondValuation_R_gt_one k n)))), one_div]

theorem secondValuation_uniformizer_lt_one : secondValuation k n (secondUniformizer k n) < 1 := by
  by_contra! hh
  have hp := one_le_pow₀ hh (n := q n)
  rw [secondValuation_uniformizer_pow] at hp
  exact not_le_of_gt ((inv_lt_one₀ (lt_trans zero_lt_one (secondValuation_R_gt_one k n))).mpr
    (secondValuation_R_gt_one k n)) hp

theorem secondUniformizer_ne_zero : secondUniformizer k n ≠ 0 := by
  intro hh
  have hp := secondValuation_uniformizer_pow k n
  rw [hh, map_zero, zero_pow (by have := q_gt_one n; omega : q n ≠ 0)] at hp
  exact (inv_ne_zero (ne_of_gt (lt_trans zero_lt_one (secondValuation_R_gt_one k n)))) hp.symm

theorem secondValuation_first_exists_R_zpow (x : FirstExtension k n) (hx : x ≠ 0) :
    ∃ m : ℤ, secondValuation k n (algebraMap (FirstExtension k n) (SecondExtension k n) x) =
      secondValuation k n (secondR k n) ^ m := by
  obtain ⟨m, hm⟩ := firstValuation_exists_R_zpow k n x hx
  have he : firstValuation k n x = firstValuation k n (firstR k n ^ m) := by rw [map_zpow₀]; exact hm
  have hh := (Valuation.HasExtension.val_map_eq_iff (firstValuation k n) (secondValuation k n) _ _).mpr he
  rw [map_zpow₀, map_zpow₀] at hh
  exact ⟨m, hh⟩

end Suzuki
