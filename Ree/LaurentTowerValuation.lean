/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentTower
public import Ladic.ValuationExtensionConstruction
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! An extending valuation on the constructed Laurent tower and its
normalization-independent pole equations. Its intrinsic value group is kept;
discreteness, completeness and the expected ramification index remain open. -/

namespace Ree.LaurentTower

open CoordinateChange
open scoped WithZero

noncomputable def baseValuation (n : ℕ) : Valuation (Base n) ℤᵐ⁰ := Valued.v

noncomputable def valuationRing (n : ℕ) : ValuationSubring (Extension n) :=
  Ladic.extensionValuationRing (baseValuation n).valuationSubring (Extension n)

noncomputable def valuation (n : ℕ) : Valuation (Extension n) (valuationRing n).ValueGroup :=
  Ladic.extensionValuation (baseValuation n).valuationSubring (Extension n)

instance valuation_extends (n : ℕ) : (baseValuation n).HasExtension (valuation n) where
  val_isEquiv_comap :=
    (Valuation.isEquiv_valuation_valuationSubring (baseValuation n)).trans
      (Ladic.extensionValuation_hasExtension (baseValuation n).valuationSubring
        (Extension n)).val_isEquiv_comap

theorem base_quotient_gt_one (n : ℕ) : 1 < baseValuation n (quotient n) := by
  change 1 < (Valued.v : Valuation (Base n) ℤᵐ⁰) (HahnSeries.single (-1) 1)
  rw [LaurentSeries.valuation_single_zpow]
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

theorem quotient_gt_one (n : ℕ) :
    1 < valuation n (algebraMap (Base n) (Extension n) (quotient n)) := by
  simpa only [map_one] using
    (Valuation.HasExtension.val_map_lt_iff (baseValuation n) (valuation n) 1 (quotient n)).mpr
      (by simpa only [map_one] using base_quotient_gt_one n)

theorem pole_value (n : ℕ) : 1 < valuation n (pole n) ∧
    valuation n (pole n) ^ (q n - 1) =
      valuation n (algebraMap (Base n) (Extension n) (quotient n)) := by
  have he : valuation n (pole n) ^ (q n - 1) =
      valuation n (algebraMap (Base n) (Extension n) (quotient n)) := by
    rw [← map_pow, quotient_equation]
  refine ⟨?_, he⟩
  by_contra! hh
  have hle := pow_le_one₀ (n := q n - 1) (show 0 ≤ valuation n (pole n) from zero_le) hh
  rw [he] at hle
  exact not_le_of_gt (quotient_gt_one n) hle

private theorem lang_value {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (n : ℕ) (x t : K) (he : lang n x = t) (ht : 1 < v t) :
    1 < v x ∧ v x ^ q n = v t := by
  have hx : 1 < v x := by
    by_contra! hh
    have hle : v (lang n x) ≤ 1 :=
      v.map_sub_le (by rw [map_pow]; exact pow_le_one₀ zero_le hh) hh
    rw [he] at hle
    exact not_le_of_gt ht hle
  refine ⟨hx, ?_⟩
  rw [← he, lang, v.map_sub_eq_of_lt_left, map_pow]
  rw [map_pow]
  exact lt_self_pow₀ hx (q_gt_one n)

theorem R_value (n : ℕ) : 1 < valuation n (coordinates n).R ∧
    valuation n (coordinates n).R ^ q n = valuation n (pole n) :=
  lang_value (valuation n) n _ _ (equations n).1 (pole_value n).1

theorem U_value (n : ℕ) : 1 < valuation n (coordinates n).U ∧
    valuation n (coordinates n).U ^ q n =
      valuation n (coordinates n).R ^ (q n + h n) := by
  have he : valuation n ((coordinates n).R ^ h n * pole n) =
      valuation n (coordinates n).R ^ (q n + h n) := by
    rw [map_mul, map_pow, ← (R_value n).2, ← pow_add]
    exact congrArg (fun d : ℕ => valuation n (coordinates n).R ^ d) (Nat.add_comm _ _)
  have hv := lang_value (valuation n) n _ _ (equations n).2.1
    (by rw [he]; exact one_lt_pow₀ (R_value n).1 (by have := q_pos n; omega))
  exact ⟨hv.1, hv.2.trans he⟩

theorem V_value (n : ℕ) : 1 < valuation n (coordinates n).V ∧
    valuation n (coordinates n).V ^ q n =
      valuation n (coordinates n).R ^ (q n + 2 * h n) := by
  have he : valuation n ((coordinates n).R ^ (2 * h n) * pole n) =
      valuation n (coordinates n).R ^ (q n + 2 * h n) := by
    rw [map_mul, map_pow, ← (R_value n).2, ← pow_add]
    exact congrArg (fun d : ℕ => valuation n (coordinates n).R ^ d) (Nat.add_comm _ _)
  have hv := lang_value (valuation n) n _ _ (equations n).2.2
    (by rw [he]; exact one_lt_pow₀ (R_value n).1 (by have := q_pos n; omega))
  exact ⟨hv.1, hv.2.trans he⟩

end Ree.LaurentTower
