/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentRecenterQuadraticTerm
import Ree.OriginalLaurentFirstPhaseScalarRoot
import Ree.RecenterPhaseCorrectionAssembly
import Mathlib.Tactic

/- The entire phase at the prescribed recentered point c0 has an AS root
in the original tower, for every cluster and translate. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem originalClusterRecenter_phaseCorrection {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    valuation n ((descentPhase n (originalClusterS n)).eval (originalClusterRecenterChartPoint n eta a) -
      (descentPhase n (originalClusterS n)).eval (originalClusterFirstChartPoint n eta a) +
      originalClusterZeta n eta ^ (2 * h n - 1) * originalClusterR n a ^ (q n * h n)) < 1 := by
  exact recenterPhaseCorrection_small (valuation n) n (originalClusterS n) (originalClusterR n a)
    (originalClusterZeta n eta ^ (2 * h n - 1))
    ((descentPhase n (originalClusterS n)).eval (originalClusterRecenterChartPoint n eta a))
    ((descentPhase n (originalClusterS n)).eval (originalClusterFirstChartPoint n eta a))
    ((descentPhase n (originalClusterS n)).derivative.eval (originalClusterFirstChartPoint n eta a) *
      originalClusterRecenterShift n eta)
    (originalClusterS n ^ (3 * h n + 2) * originalClusterFirstChartPoint n eta a ^ (m n - 2) *
      originalClusterRecenterShift n eta ^ 2)
    (originalClusterR_lang n a) (originalClusterRecenter_taylorEstimate hn eta a)
    (originalClusterRecenter_linearPhaseEstimate hn eta a)
    (originalClusterRecenter_quadraticPhaseEstimate hn eta a)

theorem originalClusterRecenterPhaseASRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    ∃ z : Extension n, z ^ 3 - z =
      (descentPhase n (originalClusterS n)).eval (originalClusterRecenterChartPoint n eta a) := by
  obtain ⟨z, hz⟩ := originalClusterFirstPhaseCorrectedASRoot hn eta a
  obtain ⟨u, hu, _⟩ := originalLaurentIntegralASRoot n
    ((descentPhase n (originalClusterS n)).eval (originalClusterRecenterChartPoint n eta a) -
      (descentPhase n (originalClusterS n)).eval (originalClusterFirstChartPoint n eta a) +
      originalClusterZeta n eta ^ (2 * h n - 1) * originalClusterR n a ^ (q n * h n))
    (originalClusterRecenter_phaseCorrection hn eta a).le
  refine ⟨z + u, ?_⟩
  rw [add_pow_char]
  linear_combination hz + hu

end Ree.LaurentTower
