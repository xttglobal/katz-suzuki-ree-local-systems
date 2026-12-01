/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstPhaseApproximation
import Ree.FirstPhasePolarIdentity
import Ree.OriginalLaurentClusterFullPolarRoot
import Mathlib.Tactic

/- The first-chart phase, with the required source polar recentering
correction, has an AS root in the original tower. The comparison with
the exact critical centre remains separate. -/
noncomputable section
namespace Ree.LaurentTower
open CoordinateChange
set_option autoImplicit false
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem originalClusterFirstTruncatedPhase_eq_polar (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterFirstTruncatedPhase n eta a =
      originalClusterPreFrobeniusScalar n eta a ^ q n := by
  have hs : originalClusterS n ≠ 0 := by
    intro hs
    have hv : 1 < valuation n (originalClusterS n) := by
      rw [originalClusterS_value]
      exact (pole_value n).1
    rw [hs, map_zero] at hv
    exact (not_lt_of_ge zero_le_one) hv
  rw [originalClusterPreFrobeniusScalar_pow_q]
  exact firstPhaseTruncation_polar_identity n (originalClusterS n) (originalClusterR n a)
    (originalClusterZeta n eta) hs (originalClusterR_lang n a) (originalClusterZeta_spec n eta)

theorem originalClusterFirstPhase_polar_error {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    valuation n ((descentPhase n (originalClusterS n)).eval (originalClusterFirstChartPoint n eta a) -
      originalClusterPreFrobeniusScalar n eta a ^ q n) < 1 := by
  rw [← originalClusterFirstTruncatedPhase_eq_polar]
  exact originalClusterFirstPhase_approximation hn eta a

theorem originalClusterFirstPhaseCorrectedASRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    ∃ z : Extension n, z ^ 3 - z =
      (descentPhase n (originalClusterS n)).eval (originalClusterFirstChartPoint n eta a) -
      originalClusterZeta n eta ^ (2 * h n - 1) * originalClusterR n a ^ (q n * h n) := by
  obtain ⟨u, hu, _⟩ := originalLaurentIntegralASRoot n
    ((descentPhase n (originalClusterS n)).eval (originalClusterFirstChartPoint n eta a) -
      originalClusterPreFrobeniusScalar n eta a ^ q n)
    (originalClusterFirstPhase_polar_error hn eta a).le
  refine ⟨originalClusterFullPolarASPrimitive n eta a + u, ?_⟩
  have hp := originalClusterFullPolarASPrimitive_equation n eta a
  have hf := originalClusterPreFrobeniusScalar_pow_q n eta a
  rw [add_pow_char]
  dsimp only [originalClusterFullPolarScalar] at hp
  linear_combination hp + hu - hf

end Ree.LaurentTower
