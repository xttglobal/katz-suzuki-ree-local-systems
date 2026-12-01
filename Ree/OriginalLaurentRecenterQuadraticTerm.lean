/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentRecenterTaylorEstimate
import Ree.RecenterQuadraticPhaseTerm
import Ladic.ValuationWeightedRatioTail
import Mathlib.Tactic

/- Source quadratic polar correction, with its full discarded block
proved strictly integral for every n >= 1. -/
noncomputable section
namespace Ree.LaurentTower
open CoordinateChange
set_option autoImplicit false

theorem originalClusterRecenter_quadraticTailSmall {n : ℕ} (hn : 1 ≤ n)
    (a : FiniteConstants n) :
    valuation n (originalClusterS n ^ h n *
      ((1 + originalClusterExpansionParameter n a ^ (3 * h n)) ^ (q n - h n - 1) - 1)) < 1 := by
  have ht := (originalClusterExpansionParameter_small n a).le
  have hb := Ladic.valuation_one_add_pow_sub_one_le (valuation n) (q n - h n - 1)
    (originalClusterExpansionParameter n a ^ (3 * h n))
    (by rw [map_pow]; exact pow_le_one₀ zero_le ht)
  rw [(valuation n).map_pow] at hb
  exact Ladic.valuation_weighted_ratio_tail_lt_one (valuation n) (originalClusterS n)
    (originalClusterExpansionParameter n a) _ (valuation n (coordinates n).R)
    (q n) (h n) (3 * h n) (R_value n).1
    (by rw [originalClusterS_value, (R_value n).2])
    (originalClusterExpansionParameter_value n a) hb (recenter_quadratic_tail_threshold hn)

theorem originalClusterRecenter_quadraticPhaseEstimate {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    valuation n (originalClusterS n ^ (3 * h n + 2) *
      originalClusterFirstChartPoint n eta a ^ (m n - 2) * originalClusterRecenterShift n eta ^ 2 -
      originalClusterZeta n eta ^ (2 * h n - 1) * originalClusterS n ^ h n) < 1 := by
  have hs : originalClusterS n ≠ 0 := by
    intro he
    have hv : 1 < valuation n (originalClusterS n) := by
      rw [originalClusterS_value]
      exact (pole_value n).1
    rw [he, map_zero] at hv
    exact (not_lt_of_ge zero_le_one) hv
  exact recenterQuadraticPhaseTerm_small (valuation n) n (originalClusterS n)
    (originalClusterZeta n eta) (originalClusterExpansionParameter n a) hs
    (originalClusterZeta_spec n eta) (originalClusterZeta_value n eta)
    (originalClusterRecenter_quadraticTailSmall hn a)

end Ree.LaurentTower
