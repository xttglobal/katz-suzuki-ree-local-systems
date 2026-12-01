/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstRecenterScalarClass
import Ree.OriginalLaurentExactCenterPhaseComparison
import Mathlib.Tactic

noncomputable section
namespace Ree.LaurentTower
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The full source AS-class identity at the exact centre, with its
primitive in the degree-q first-coordinate field. -/
theorem originalExactCriticalCenter_scalarClassASRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    ∃ z : firstField n, z ^ 3 - z =
      (descentPhase n (originalFirstClusterS n)).eval (originalExactCriticalCenter hn eta a) -
        originalFirstScalarClass n eta a := by
  obtain ⟨u, hu⟩ := originalFirstRecenterScalarClassASRoot hn eta a
  obtain ⟨v, hv⟩ := originalExactCriticalCenter_phaseDifferenceASRoot hn eta a
  refine ⟨u + v, ?_⟩
  rw [add_pow_char]
  linear_combination hu + hv

end Ree.LaurentTower
