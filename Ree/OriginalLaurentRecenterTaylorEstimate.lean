/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentRecenterUnitValues
import Ree.PhaseQuadraticShiftValuation
import Ree.RecenterTailStrictThresholds
import Ladic.ValuationInversePowerTail
import Mathlib.Tactic

/- The full recentering phase difference has its original linear and
quadratic terms, with every higher remainder strictly integral. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false

theorem originalClusterRecenter_weightedTailBounds {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    valuation n (originalClusterS n ^ Ree.a n *
      ((originalClusterFirstChartPoint n eta a + originalClusterRecenterShift n eta) ^ D n -
        originalClusterFirstChartPoint n eta a ^ (D n - 1) *
          (originalClusterFirstChartPoint n eta a + originalClusterRecenterShift n eta))) < 1 ∧
    valuation n (originalClusterS n ^ (3 * h n + 2) *
      ((originalClusterFirstChartPoint n eta a + originalClusterRecenterShift n eta) ^ m n -
        originalClusterFirstChartPoint n eta a ^ (m n - 2) *
          (originalClusterFirstChartPoint n eta a + originalClusterRecenterShift n eta) ^ 2)) < 1 ∧
    valuation n (originalClusterS n ^ (2 * h n + 1) *
      ((originalClusterFirstChartPoint n eta a + originalClusterRecenterShift n eta) ^ l n -
        originalClusterFirstChartPoint n eta a ^ (l n - 1) *
          (originalClusterFirstChartPoint n eta a + originalClusterRecenterShift n eta))) < 1 ∧
    valuation n (originalClusterS n *
      ((originalClusterFirstChartPoint n eta a + originalClusterRecenterShift n eta) ^ e n -
        originalClusterFirstChartPoint n eta a ^ (e n - 1) *
          (originalClusterFirstChartPoint n eta a + originalClusterRecenterShift n eta))) < 1 := by
  have hw := originalClusterFirstChartPoint_value n eta a
  have hd := (originalClusterRecenterShift_small n eta).le
  have hs : 1 < valuation n (originalClusterS n) := by
    rw [originalClusterS_value]
    exact (pole_value n).1
  have ht (d k : ℕ) (error : Extension n)
      (he : valuation n error ≤ valuation n (originalClusterRecenterShift n eta) ^ k)
      (hk : d < (h n + 1) * k) : valuation n (originalClusterS n ^ d * error) < 1 :=
    Ladic.valuation_inverse_power_tail_lt_one (valuation n) (originalClusterS n)
      (originalClusterRecenterShift n eta) error (h n + 1) d k hs
      (originalClusterRecenterShift_value n eta) he hk
  refine ⟨ht _ _ _ (phase_D_shift_bound _ n _ _ hw hd) (recenter_D_tail_threshold hn),
    ht _ _ _ (phase_m_shift_bound _ n _ _ hw hd) (recenter_m_tail_threshold hn),
    ht _ _ _ (phase_l_shift_bound _ n _ _ hw hd) (recenter_l_tail_threshold hn), ?_⟩
  simpa only [pow_one] using
    ht 1 _ _ (phase_e_shift_bound _ n _ _ hw hd) (recenter_e_tail_threshold hn)

theorem originalClusterRecenter_taylorEstimate {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    valuation n ((descentPhase n (originalClusterS n)).eval (originalClusterRecenterChartPoint n eta a) -
      (descentPhase n (originalClusterS n)).eval (originalClusterFirstChartPoint n eta a) -
      (descentPhase n (originalClusterS n)).derivative.eval (originalClusterFirstChartPoint n eta a) *
        originalClusterRecenterShift n eta +
      originalClusterS n ^ (3 * h n + 2) * originalClusterFirstChartPoint n eta a ^ (m n - 2) *
        originalClusterRecenterShift n eta ^ 2) < 1 := by
  obtain ⟨hD, hm, hl, he⟩ := originalClusterRecenter_weightedTailBounds hn eta a
  exact phaseQuadraticShift_small (valuation n) hn (originalClusterS n)
    (originalClusterFirstChartPoint n eta a) (originalClusterRecenterShift n eta) hD hm hl he

end Ree.LaurentTower
