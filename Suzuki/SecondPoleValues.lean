/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondValuation

/-! Pole orders relative to the explicit second uniformizer. The valuation
statements are exact identities in the intrinsic value group.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

theorem secondValuation_of_power (x : SecondExtension k n) (m : ℕ)
    (hx : secondValuation k n x ^ q n = secondValuation k n (secondR k n) ^ m) :
    secondValuation k n x = secondValuation k n (secondUniformizer k n) ^ (-(m : ℤ)) := by
  apply (pow_left_inj₀ zero_le zero_le (by have := q_gt_one n; omega : q n ≠ 0)).mp
  rw [hx, zpow_neg, zpow_natCast, inv_pow, pow_right_comm, secondValuation_uniformizer_pow, inv_pow, inv_inv]

theorem secondValuation_R_normalized :
    secondValuation k n (secondR k n) = secondValuation k n (secondUniformizer k n) ^ (-(q n : ℤ)) :=
  secondValuation_of_power k n _ _ rfl

theorem secondValuation_Z_normalized :
    secondValuation k n (secondZ k n) = secondValuation k n (secondUniformizer k n) ^ (-((q n + h n : ℕ) : ℤ)) :=
  secondValuation_of_power k n _ _ (secondValuation_Z k n).2

theorem secondValuation_A_normalized :
    secondValuation k n (secondAuxiliaryA k n) =
      secondValuation k n (secondUniformizer k n) ^ (-((q n + 2 * h n : ℕ) : ℤ)) :=
  secondValuation_of_power k n _ _ (secondValuation_A k n).2

theorem secondValuation_B_normalized :
    secondValuation k n (secondAuxiliaryB k n) =
      secondValuation k n (secondUniformizer k n) ^ (-((q n + 2 * h n + 1 : ℕ) : ℤ)) :=
  secondValuation_of_power k n _ _ (secondValuation_B k n).2

theorem secondValuation_R_lt_A : secondValuation k n (secondR k n) < secondValuation k n (secondAuxiliaryA k n) := by
  rw [secondValuation_R_normalized, secondValuation_A_normalized]
  apply zpow_right_strictAnti₀ ((secondValuation k n).pos_iff.mpr (secondUniformizer_ne_zero k n))
    (secondValuation_uniformizer_lt_one k n)
  have := h_pos n
  push_cast
  omega

theorem secondValuation_R_mul_B_lt_A_sq :
    secondValuation k n (secondR k n) * secondValuation k n (secondAuxiliaryB k n) <
      secondValuation k n (secondAuxiliaryA k n) ^ 2 := by
  rw [secondValuation_R_normalized, secondValuation_B_normalized, secondValuation_A_normalized]
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ((map_ne_zero _).mpr (secondUniformizer_ne_zero k n))]
  apply zpow_right_strictAnti₀ ((secondValuation k n).pos_iff.mpr (secondUniformizer_ne_zero k n))
    (secondValuation_uniformizer_lt_one k n)
  have := h_pos n
  push_cast
  omega

theorem secondValuation_B_lt_A_mul_R :
    secondValuation k n (secondAuxiliaryB k n) <
      secondValuation k n (secondAuxiliaryA k n) * secondValuation k n (secondR k n) := by
  rw [secondValuation_R_normalized, secondValuation_B_normalized, secondValuation_A_normalized,
    ← zpow_add₀ ((map_ne_zero _).mpr (secondUniformizer_ne_zero k n))]
  apply zpow_right_strictAnti₀ ((secondValuation k n).pos_iff.mpr (secondUniformizer_ne_zero k n))
    (secondValuation_uniformizer_lt_one k n)
  have := q_gt_one n
  push_cast
  omega

end Suzuki
