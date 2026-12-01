/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondInertia
import Suzuki.SecondPoleValues
import Suzuki.TowerAuxiliaryAction

/-! Exact auxiliary-coordinate displacements and their values for central
and noncentral translations in the second field.
-/

namespace Suzuki

theorem map_towerAuxiliaryA {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (n : ℕ) (R Z : K) :
    f (towerAuxiliaryA n R Z) = towerAuxiliaryA n (f R) (f Z) := by simp [towerAuxiliaryA]

theorem map_towerAuxiliaryB {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (n : ℕ) (R Z : K) :
    f (towerAuxiliaryB n R Z) = towerAuxiliaryB n (f R) (f Z) := by simp [towerAuxiliaryB, map_towerAuxiliaryA]

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

theorem secondTranslation_A (a b : SuzukiField n) :
    secondTranslation k n c a b (secondAuxiliaryA k n) = secondAuxiliaryA k n +
      secondConstants k n c a ^ (2 * h n) * secondR k n + secondConstants k n c (towerShiftA n a b) := by
  change (secondTranslation k n c a b).toRingHom (towerAuxiliaryA n _ _) = _
  rw [map_towerAuxiliaryA]
  change towerAuxiliaryA n (secondTranslation k n c a b (secondR k n))
    (secondTranslation k n c a b (secondZ k n)) = _
  rw [secondTranslation_R, secondTranslation_Z, towerAuxiliaryA_translate n _ _ _ _ (secondConstants_pow_q k n c a)]
  simp [secondAuxiliaryA, towerShiftA]

theorem secondTranslation_B (a b : SuzukiField n) :
    secondTranslation k n c a b (secondAuxiliaryB k n) = secondAuxiliaryB k n +
      secondConstants k n c a * secondAuxiliaryA k n + secondConstants k n c b ^ (2 * h n) * secondR k n +
        secondConstants k n c (towerShiftB n a b) := by
  change (secondTranslation k n c a b).toRingHom (towerAuxiliaryB n _ _) = _
  rw [map_towerAuxiliaryB]
  change towerAuxiliaryB n (secondTranslation k n c a b (secondR k n))
    (secondTranslation k n c a b (secondZ k n)) = _
  rw [secondTranslation_R, secondTranslation_Z, towerAuxiliaryB_translate n _ _ _ _ (secondConstants_pow_q k n c a)]
  simp [secondAuxiliaryB, secondAuxiliaryA, towerShiftB, towerShiftA]

theorem secondTranslation_A_difference (a b : SuzukiField n) :
    secondTranslation k n c a b (secondAuxiliaryA k n) - secondAuxiliaryA k n =
      secondConstants k n c a ^ (2 * h n) * secondR k n + secondConstants k n c (towerShiftA n a b) := by
  rw [secondTranslation_A]
  ring

theorem secondTranslation_B_difference (a b : SuzukiField n) :
    secondTranslation k n c a b (secondAuxiliaryB k n) - secondAuxiliaryB k n =
      secondConstants k n c a * secondAuxiliaryA k n + secondConstants k n c b ^ (2 * h n) * secondR k n +
        secondConstants k n c (towerShiftB n a b) := by
  rw [secondTranslation_B]
  ring

omit [CharP k 2] in
theorem secondValuation_constants_le_one (a : SuzukiField n) : secondValuation k n (secondConstants k n c a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [secondValuation_constants k n c a ha]

theorem secondTranslation_A_difference_value (a b : SuzukiField n) (ha : a ≠ 0) :
    secondValuation k n (secondTranslation k n c a b (secondAuxiliaryA k n) - secondAuxiliaryA k n) =
      secondValuation k n (secondR k n) := by
  rw [secondTranslation_A_difference]
  have hp : secondValuation k n (secondConstants k n c a ^ (2 * h n) * secondR k n) =
      secondValuation k n (secondR k n) := by
    rw [map_mul, map_pow, secondValuation_constants k n c a ha, one_pow, one_mul]
  rw [(secondValuation k n).map_add_eq_of_lt_left, hp]
  rw [hp]
  exact lt_of_le_of_lt (secondValuation_constants_le_one k n c _) (secondValuation_R_gt_one k n)

theorem secondTranslation_B_difference_value (a b : SuzukiField n) (ha : a ≠ 0) :
    secondValuation k n (secondTranslation k n c a b (secondAuxiliaryB k n) - secondAuxiliaryB k n) =
      secondValuation k n (secondAuxiliaryA k n) := by
  rw [secondTranslation_B_difference, add_assoc]
  have hp : secondValuation k n (secondConstants k n c a * secondAuxiliaryA k n) =
      secondValuation k n (secondAuxiliaryA k n) := by
    rw [map_mul, secondValuation_constants k n c a ha, one_mul]
  rw [(secondValuation k n).map_add_eq_of_lt_left, hp]
  rw [hp]
  apply (secondValuation k n).map_add_lt
  · rw [map_mul, map_pow]
    have hb := pow_le_one₀ zero_le (secondValuation_constants_le_one k n c b) (n := 2 * h n)
    have hbound : secondValuation k n (secondConstants k n c b) ^ (2 * h n) *
        secondValuation k n (secondR k n) ≤ secondValuation k n (secondR k n) := by
      simpa using mul_le_mul_of_nonneg_right hb (zero_le : 0 ≤ secondValuation k n (secondR k n))
    exact lt_of_le_of_lt hbound (secondValuation_R_lt_A k n)
  · exact lt_of_le_of_lt (secondValuation_constants_le_one k n c _) (secondValuation_A k n).1

theorem secondTranslation_central_A_difference (b : SuzukiField n) :
    secondTranslation k n c 0 b (secondAuxiliaryA k n) - secondAuxiliaryA k n =
      secondConstants k n c b ^ (2 * h n) := by
  rw [secondTranslation_A_difference]
  simp [towerShiftA, zero_pow (by have := h_pos n; omega : 2 * h n ≠ 0)]

theorem secondTranslation_central_A_difference_value (b : SuzukiField n) (hb : b ≠ 0) :
    secondValuation k n (secondTranslation k n c 0 b (secondAuxiliaryA k n) - secondAuxiliaryA k n) = 1 := by
  rw [secondTranslation_central_A_difference, map_pow, secondValuation_constants k n c b hb, one_pow]

theorem secondTranslation_central_B_difference_value (b : SuzukiField n) (hb : b ≠ 0) :
    secondValuation k n (secondTranslation k n c 0 b (secondAuxiliaryB k n) - secondAuxiliaryB k n) =
      secondValuation k n (secondR k n) := by
  rw [secondTranslation_B_difference, map_zero, zero_mul, zero_add]
  have hp : secondValuation k n (secondConstants k n c b ^ (2 * h n) * secondR k n) =
      secondValuation k n (secondR k n) := by
    rw [map_mul, map_pow, secondValuation_constants k n c b hb, one_pow, one_mul]
  rw [(secondValuation k n).map_add_eq_of_lt_left, hp]
  rw [hp]
  exact lt_of_le_of_lt (secondValuation_constants_le_one k n c _) (secondValuation_R_gt_one k n)

end Suzuki
