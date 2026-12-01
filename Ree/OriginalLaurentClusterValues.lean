/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentCriticalClusterScalars
import Ree.LaurentResidue
import Mathlib.Tactic

/- Intrinsic, normalization-independent valuations of the
critical-cluster coordinates and their small expansion parameter. -/
noncomputable section
namespace Ree.LaurentTower
open CoordinateChange
set_option autoImplicit false

theorem originalClusterNativeDelta_value (n : ℕ) :
    valuation n (originalClusterNativeDelta n) = 1 := by
  apply (pow_eq_one_iff_of_nonneg (show 0 ≤ valuation n (originalClusterNativeDelta n)
    from zero_le) (Nat.sub_pos_of_lt (q_gt_one n)).ne').mp
  rw [← map_pow, originalClusterNativeDelta_spec]
  simp

theorem originalClusterZeta_value (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    valuation n (originalClusterZeta n eta) = 1 := by
  apply (pow_eq_one_iff_of_nonneg (show 0 ≤ valuation n (originalClusterZeta n eta)
    from zero_le) (Nat.sub_pos_of_lt (q_gt_one n)).ne').mp
  rw [← map_pow, originalClusterZeta_spec]
  simp

theorem originalClusterS_value (n : ℕ) :
    valuation n (originalClusterS n) = valuation n (pole n) := by
  rw [originalClusterS, map_mul, originalClusterNativeDelta_value, one_mul]

theorem originalClusterR_value (n : ℕ) (a : FiniteConstants n) :
    valuation n (originalClusterR n a) = valuation n (coordinates n).R := by
  have ha : valuation n (constantEmbedding n a) ≤ 1 := by
    change valuation n (geometricConstants n (algebraMap (FiniteConstants n) (Constants n) a)) ≤ 1
    exact geometricConstants_integral n _
  rw [originalClusterR, map_mul, originalClusterNativeDelta_value, one_mul]
  exact (valuation n).map_add_eq_of_lt_left (ha.trans_lt (R_value n).1)

def originalClusterExpansionParameter (n : ℕ) (a : FiniteConstants n) : Extension n :=
  originalClusterR n a / originalClusterS n

theorem originalClusterExpansionParameter_value (n : ℕ) (a : FiniteConstants n) :
    valuation n (originalClusterExpansionParameter n a) =
      valuation n (coordinates n).R / valuation n (coordinates n).R ^ q n := by
  rw [originalClusterExpansionParameter, map_div₀, originalClusterR_value,
    originalClusterS_value, (R_value n).2]

theorem originalClusterExpansionParameter_small (n : ℕ) (a : FiniteConstants n) :
    valuation n (originalClusterExpansionParameter n a) < 1 := by
  rw [originalClusterExpansionParameter_value]
  exact (div_lt_one₀ (pow_pos (zero_lt_one.trans (R_value n).1) _)).mpr
    (lt_self_pow₀ (R_value n).1 (q_gt_one n))

end Ree.LaurentTower
