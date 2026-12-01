/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstDerivativeEstimate
import Ree.RecenterLinearPhaseTerm
import Mathlib.Tactic

/- The recentered source approximation and its linear phase
contribution, with every source quantity constructed. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false

def originalClusterRecenterShift (n : ℕ) (eta : (FiniteConstants n)ˣ) : Extension n :=
  -originalClusterZeta n eta ^ h n / originalClusterS n ^ (h n + 1)

def originalClusterRecenterChartPoint (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : Extension n :=
  originalClusterFirstChartPoint n eta a + originalClusterRecenterShift n eta

theorem originalClusterRecenterShift_value (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    valuation n (originalClusterRecenterShift n eta) =
      1 / valuation n (originalClusterS n) ^ (h n + 1) := by
  rw [originalClusterRecenterShift, map_div₀, (valuation n).map_neg, map_pow, map_pow,
    originalClusterZeta_value, one_pow]

theorem originalClusterRecenterShift_small (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    valuation n (originalClusterRecenterShift n eta) < 1 := by
  have hs : 1 < valuation n (originalClusterS n) := by
    rw [originalClusterS_value]
    exact (pole_value n).1
  rw [originalClusterRecenterShift_value]
  exact (div_lt_one₀ (pow_pos (zero_lt_one.trans hs) _)).mpr
    (one_lt_pow₀ hs (Nat.succ_ne_zero _))

theorem originalClusterRecenter_linearPhaseEstimate {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    valuation n ((descentPhase n (originalClusterS n)).derivative.eval
      (originalClusterFirstChartPoint n eta a) * originalClusterRecenterShift n eta -
      (-originalClusterZeta n eta ^ (2 * h n - 1) * originalClusterS n ^ h n +
        originalClusterZeta n eta ^ (2 * h n - 1) * originalClusterR n a ^ h n)) < 1 := by
  have hs : originalClusterS n ≠ 0 := by
    intro he
    have hv : 1 < valuation n (originalClusterS n) := by
      rw [originalClusterS_value]
      exact (pole_value n).1
    rw [he, map_zero] at hv
    exact (not_lt_of_ge zero_le_one) hv
  exact recenterLinearPhaseTerm_small (valuation n) n (originalClusterS n) (originalClusterR n a)
    (originalClusterZeta n eta)
    ((descentPhase n (originalClusterS n)).derivative.eval (originalClusterFirstChartPoint n eta a))
    hs (originalClusterZeta_value n eta) (originalClusterFirstDerivative_recenterEstimate hn eta a)

end Ree.LaurentTower
