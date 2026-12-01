/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalReeOrbitSumTameValue

/-! The branch-zero translation retains the original leading tangent
coefficient -1 at the marked pole. The relative strict error is proved. -/
noncomputable section
namespace Ree.RationalEquationField
set_option autoImplicit false

theorem originalOrbitBranchNormalized_error_le_one {n : ℕ} (hn : 1 ≤ n) :
    valuation n ((originalReeOrbitSum n -
      algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn)) +
        originalTameOrbitTerm n) ≤ 1 := by
  have hc : valuation n (algebraMap (LaurentTower.Constants n) (embeddedField n)
      (originalOrbitTameValue hn)) ≤ 1 := geometricConstants_integral n _
  have he := (valuation n).map_sub_le (originalReeOrbitSum_leading_error n).le hc
  have hid : (originalReeOrbitSum n -
      algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn)) +
        originalTameOrbitTerm n = (originalReeOrbitSum n + originalTameOrbitTerm n) -
      algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn) := by ring
  rw [hid]
  exact he

theorem originalOrbitBranchNormalized_value {n : ℕ} (hn : 1 ≤ n) :
    valuation n (originalReeOrbitSum n -
      algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn)) =
        valuation n (originalTameOrbitTerm n) := by
  have ht : 1 < valuation n (originalReeOrbitSum n) := by
    rw [originalReeOrbitSum_value]
    simpa only [originalTameOrbitTerm, map_pow] using originalTameOrbitTerm_value_gt_one n
  have hc : valuation n (algebraMap (LaurentTower.Constants n) (embeddedField n)
      (originalOrbitTameValue hn)) < valuation n (originalReeOrbitSum n) :=
    (geometricConstants_integral n _).trans_lt ht
  rw [(valuation n).map_sub_eq_of_lt_left hc, originalReeOrbitSum_value]
  exact ((valuation n).map_pow _ _).symm

theorem originalOrbitBranchNormalized_leading_minus_one {n : ℕ} (hn : 1 ≤ n) :
    valuation n (((originalReeOrbitSum n -
      algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn)) +
        originalTameOrbitTerm n) / originalTameOrbitTerm n) < 1 := by
  rw [(valuation n).map_div]
  exact (div_lt_one₀ (zero_lt_one.trans (originalTameOrbitTerm_value_gt_one n))).mpr
    ((originalOrbitBranchNormalized_error_le_one hn).trans_lt
      (originalTameOrbitTerm_value_gt_one n))

end Ree.RationalEquationField
