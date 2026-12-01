/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.RecenterDerivativeConstantBound
import Ree.OriginalLaurentRecenterLinearTerm

/- The source c0 satisfies the quantitative derivative bound, for every
cluster and translate in the original Laurent field. -/
namespace Ree.LaurentTower
set_option autoImplicit false

theorem originalClusterRecenter_derivativeConstant_bound {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    valuation n ((descentPhase n (originalClusterS n)).derivative.eval
      (originalClusterRecenterChartPoint n eta a) /
        originalClusterS n ^ (3 * h n + 1)) ≤
      valuation n (coordinates n).R ^ h n /
        valuation n (originalClusterS n) ^ (2 * h n) := by
  have hs : originalClusterS n ≠ 0 := by
    intro he
    have hv : 1 < valuation n (originalClusterS n) := by
      rw [originalClusterS_value]
      exact (pole_value n).1
    rw [he, map_zero] at hv
    exact (not_lt_of_ge zero_le_one) hv
  have hsv : valuation n (originalClusterS n) = valuation n (coordinates n).R ^ q n := by
    rw [originalClusterS_value, (R_value n).2]
  rw [originalClusterRecenterChartPoint, originalClusterFirstChartPoint,
    originalClusterExpansionParameter, originalClusterRecenterShift, neg_div, ← sub_eq_add_neg]
  exact recenterDerivativeConstant_bound hn (valuation n) (originalClusterS n)
    (originalClusterZeta n eta) (originalClusterR n a) (valuation n (coordinates n).R)
    (R_value n).1 hs hsv (originalClusterR_value n a) (originalClusterZeta_spec n eta)
    (originalClusterZeta_value n eta) (originalClusterR_lang n a)

end Ree.LaurentTower
