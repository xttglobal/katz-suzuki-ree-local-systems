/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentCriticalCenterSeparation

/- The original quadratic discs of radius (3h+2)/2 are pairwise
disjoint. The radius is specified intrinsically by its squared valuation. -/
namespace Ree.LaurentTower
set_option autoImplicit false

theorem originalExactCriticalCenter_pair_distance_lower {n : ℕ} (hn : 1 ≤ n)
    (p r : (FiniteConstants n)ˣ × FiniteConstants n) (hne : p ≠ r) :
    1 / firstCoordinateValuation n (originalFirstClusterS n) ≤
      firstCoordinateValuation n (originalExactCriticalCenter hn p.1 p.2 -
        originalExactCriticalCenter hn r.1 r.2) := by
  by_cases heta : p.1 = r.1
  · have ha : p.2 ≠ r.2 := fun h => hne (Prod.ext heta h)
    rw [heta, originalExactCriticalCenter_sameCluster_difference_value hn r.1 p.2 r.2 ha]
  · rw [originalExactCriticalCenter_differentCluster_difference_value hn p.1 r.1 p.2 r.2 heta,
      one_div]
    exact inv_le_one_of_one_le₀ (originalFirstClusterS_value_gt_one n).le

theorem originalCriticalDisc_radius_lt_separation {n : ℕ} (hn : 1 ≤ n)
    (radius : (valuationRing n).ValueGroup)
    (hr : radius ^ 2 ≤ 1 / firstCoordinateValuation n (originalFirstClusterS n) ^ (3 * h n + 2)) :
    radius < 1 / firstCoordinateValuation n (originalFirstClusterS n) := by
  have hs := originalFirstClusterS_value_gt_one n
  apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
  apply lt_of_le_of_lt hr
  rw [div_pow, one_pow, one_div, one_div]
  exact (inv_lt_inv₀ (pow_pos (zero_lt_one.trans hs) _) (pow_pos (zero_lt_one.trans hs) _)).mpr
    (pow_lt_pow_right₀ hs (by have := h_pos n; omega))

theorem originalExactCriticalCenter_discs_disjoint {n : ℕ} (hn : 1 ≤ n)
    (radius : (valuationRing n).ValueGroup)
    (hr : radius ^ 2 ≤ 1 / firstCoordinateValuation n (originalFirstClusterS n) ^ (3 * h n + 2))
    (p r : (FiniteConstants n)ˣ × FiniteConstants n) (hne : p ≠ r) :
    Disjoint
      {w : firstField n | firstCoordinateValuation n (w - originalExactCriticalCenter hn p.1 p.2) ≤ radius}
      {w : firstField n | firstCoordinateValuation n (w - originalExactCriticalCenter hn r.1 r.2) ≤ radius} := by
  apply Set.disjoint_left.mpr
  intro w hwP hwR
  have he : originalExactCriticalCenter hn p.1 p.2 - originalExactCriticalCenter hn r.1 r.2 =
      (w - originalExactCriticalCenter hn r.1 r.2) -
        (w - originalExactCriticalCenter hn p.1 p.2) := by ring
  have hv := (firstCoordinateValuation n).map_sub_le hwR hwP
  rw [← he] at hv
  exact (not_le_of_gt (originalCriticalDisc_radius_lt_separation hn radius hr))
    ((originalExactCriticalCenter_pair_distance_lower hn p r hne).trans hv)

theorem originalExactCriticalCenter_squaredDiscs_disjoint {n : ℕ} (hn : 1 ≤ n)
    (p r : (FiniteConstants n)ˣ × FiniteConstants n) (hne : p ≠ r) :
    Disjoint
      {w : firstField n | firstCoordinateValuation n (w - originalExactCriticalCenter hn p.1 p.2) ^ 2 ≤
        1 / firstCoordinateValuation n (originalFirstClusterS n) ^ (3 * h n + 2)}
      {w : firstField n | firstCoordinateValuation n (w - originalExactCriticalCenter hn r.1 r.2) ^ 2 ≤
        1 / firstCoordinateValuation n (originalFirstClusterS n) ^ (3 * h n + 2)} := by
  apply Set.disjoint_left.mpr
  intro w hwP hwR
  let vp := firstCoordinateValuation n (w - originalExactCriticalCenter hn p.1 p.2)
  let vr := firstCoordinateValuation n (w - originalExactCriticalCenter hn r.1 r.2)
  let radius := max vp vr
  have hr : radius ^ 2 ≤ 1 / firstCoordinateValuation n (originalFirstClusterS n) ^ (3 * h n + 2) := by
    by_cases hp : vp ≤ vr
    · rw [show radius = vr from max_eq_right hp]
      exact hwR
    · rw [show radius = vp from max_eq_left (le_of_not_ge hp)]
      exact hwP
  have hdis := originalExactCriticalCenter_discs_disjoint hn radius hr p r hne
  exact (Set.disjoint_left.mp hdis) (le_max_left vp vr) (le_max_right vp vr)

end Ree.LaurentTower
