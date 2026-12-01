/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentExactCriticalCenterValues
import Ree.OriginalLaurentFirstCoordinateIntegralASRoot
import Ree.ExactCenterPhaseIntegralComparison
import Mathlib.Tactic

noncomputable section
namespace Ree.LaurentTower
open Polynomial

theorem originalExactCriticalCenter_phaseIntegral {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    firstCoordinateValuation n
      ((descentPhase n (originalFirstClusterS n)).eval (originalExactCriticalCenter hn eta a) -
        (descentPhase n (originalFirstClusterS n)).eval (originalFirstRecenterPoint n eta a)) < 1 := by
  let c := originalExactCriticalCenter hn eta a
  let c0 := originalFirstRecenterPoint n eta a
  let v := firstCoordinateValuation n
  have hswap : c0 - c = -(c - c0) := by ring
  have hd : v (c0 - c) ≤ 1 / v (originalFirstClusterS n) ^ (2 * h n) := by
    rw [hswap, v.map_neg]
    exact originalExactCriticalCenter_distanceWeak hn eta a
  have hp := exactCenterPhase_integralComparison v hn (originalFirstClusterS n) c (c0 - c)
    (originalFirstClusterS_value_gt_one n) (originalExactCriticalCenter_value hn eta a)
    hd (originalExactCriticalCenter_isRoot hn eta a)
  have hc : c + (c0 - c) = c0 := by ring
  rw [hc] at hp
  have he : (descentPhase n (originalFirstClusterS n)).eval c -
      (descentPhase n (originalFirstClusterS n)).eval c0 =
      -((descentPhase n (originalFirstClusterS n)).eval c0 -
        (descentPhase n (originalFirstClusterS n)).eval c) := by ring
  change v ((descentPhase n (originalFirstClusterS n)).eval c -
    (descentPhase n (originalFirstClusterS n)).eval c0) < 1
  rw [he, v.map_neg]
  exact hp

theorem originalExactCriticalCenter_phaseDifferenceASRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    ∃ z : firstField n, z ^ 3 - z =
      (descentPhase n (originalFirstClusterS n)).eval (originalExactCriticalCenter hn eta a) -
        (descentPhase n (originalFirstClusterS n)).eval (originalFirstRecenterPoint n eta a) := by
  obtain ⟨z, hz, _⟩ := originalFirstCoordinateIntegralASRoot n _
    (originalExactCriticalCenter_phaseIntegral hn eta a).le
  exact ⟨z, hz⟩

end Ree.LaurentTower
