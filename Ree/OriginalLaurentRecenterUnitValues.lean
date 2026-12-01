/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentRecenterLinearTerm
import Mathlib.Tactic

/- The two source approximations are valued units. -/
namespace Ree.LaurentTower
set_option autoImplicit false

theorem originalClusterFirstChartPoint_value (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : valuation n (originalClusterFirstChartPoint n eta a) = 1 := by
  have ht : valuation n (originalClusterExpansionParameter n a) < valuation n 1 := by
    simpa only [map_one] using originalClusterExpansionParameter_small n a
  rw [originalClusterFirstChartPoint, map_mul, originalClusterZeta_value, one_mul,
    (valuation n).map_add_eq_of_lt_left ht, map_one]

theorem originalClusterRecenterChartPoint_value (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : valuation n (originalClusterRecenterChartPoint n eta a) = 1 := by
  have ht : valuation n (originalClusterRecenterShift n eta) <
      valuation n (originalClusterFirstChartPoint n eta a) := by
    rw [originalClusterFirstChartPoint_value]
    exact originalClusterRecenterShift_small n eta
  rw [originalClusterRecenterChartPoint, (valuation n).map_add_eq_of_lt_left ht,
    originalClusterFirstChartPoint_value]

end Ree.LaurentTower
