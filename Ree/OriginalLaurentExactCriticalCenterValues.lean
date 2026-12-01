/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentExactCriticalCenters

/- The exact source centres are valued units; their quantitative
distance implies the integral phase-comparison radius. -/
namespace Ree.LaurentTower
set_option autoImplicit false

theorem originalExactCriticalCenter_distanceWeak {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    firstCoordinateValuation n
      (originalExactCriticalCenter hn eta a - originalFirstRecenterPoint n eta a) ≤
      1 / firstCoordinateValuation n (originalFirstClusterS n) ^ (2 * h n) := by
  apply le_trans (originalExactCriticalCenter_distance hn eta a)
  have hr := (R_value n).1
  have hs : valuation n (originalClusterS n) = valuation n (coordinates n).R ^ q n := by
    rw [originalClusterS_value, (R_value n).2]
  have hq : h n ≤ q n := by have := three_h_le_q n; omega
  have hb : valuation n (coordinates n).R ^ h n ≤ valuation n (originalClusterS n) := by
    rw [hs]
    exact pow_le_pow_right₀ hr.le hq
  have hsp : 0 < valuation n (originalClusterS n) :=
    zero_lt_one.trans (originalFirstClusterS_value_gt_one n)
  change valuation n (coordinates n).R ^ h n /
    valuation n (originalClusterS n) ^ (2 * h n + 1) ≤
      1 / valuation n (originalClusterS n) ^ (2 * h n)
  rw [pow_succ, ← div_div, div_right_comm]
  exact (div_le_div_iff_of_pos_right (pow_pos hsp _)).mpr
    (div_le_one_of_le₀ hb zero_le)

theorem originalExactCriticalCenter_small_distance {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    firstCoordinateValuation n
      (originalExactCriticalCenter hn eta a - originalFirstRecenterPoint n eta a) < 1 := by
  apply lt_of_le_of_lt (originalExactCriticalCenter_distanceWeak hn eta a)
  have hs := originalFirstClusterS_value_gt_one n
  exact (div_lt_one₀ (pow_pos (zero_lt_one.trans hs) _)).mpr
    (one_lt_pow₀ hs (by have := h_pos n; omega))

theorem originalExactCriticalCenter_value {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    firstCoordinateValuation n (originalExactCriticalCenter hn eta a) = 1 := by
  have hc0 : firstCoordinateValuation n (originalFirstRecenterPoint n eta a) = 1 :=
    originalClusterRecenterChartPoint_value n eta a
  have hs : firstCoordinateValuation n
      (originalExactCriticalCenter hn eta a - originalFirstRecenterPoint n eta a) <
      firstCoordinateValuation n (originalFirstRecenterPoint n eta a) := by
    rw [hc0]
    exact originalExactCriticalCenter_small_distance hn eta a
  have he : originalFirstRecenterPoint n eta a +
      (originalExactCriticalCenter hn eta a - originalFirstRecenterPoint n eta a) =
      originalExactCriticalCenter hn eta a := by ring
  have hnorm := (firstCoordinateValuation n).map_add_eq_of_lt_left hs
  rwa [he, hc0] at hnorm

end Ree.LaurentTower
