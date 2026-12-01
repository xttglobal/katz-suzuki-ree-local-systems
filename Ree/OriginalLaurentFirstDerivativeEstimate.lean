/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstPhaseApproximation
import Ree.FirstDerivativeRecenterEstimate
import Ree.DerivativeTailStrictThresholds
import Ladic.ValuationWeightedRatioTail
import Mathlib.Tactic

/- The source's strong first-derivative recentering estimate in the
unchanged original Laurent field, for every cluster and translate. -/
noncomputable section
namespace Ree.LaurentTower
open CoordinateChange Polynomial
set_option autoImplicit false

theorem originalClusterFirstDerivative_weightedTailBounds {n : ℕ} (hn : 1 ≤ n)
    (a : FiniteConstants n) :
    valuation n (originalClusterS n ^ (q n + 2 * h n) *
      (1 - (1 + originalClusterExpansionParameter n a ^ q n) ^ (q n - 1) -
        originalClusterExpansionParameter n a ^ q n)) < 1 ∧
    valuation n (originalClusterS n ^ (2 * h n + 1) *
      ((1 + originalClusterExpansionParameter n a) *
        ((1 + originalClusterExpansionParameter n a ^ (3 * h n)) ^ (q n - h n - 1) - 1))) < 1 ∧
    valuation n (originalClusterS n ^ h n *
      ((1 + originalClusterExpansionParameter n a ^ h n) ^ (2 * q n - 3 * h n - 1) -
        (1 - originalClusterExpansionParameter n a ^ h n))) < 1 := by
  have ht := (originalClusterExpansionParameter_small n a).le
  have hs : valuation n (originalClusterS n) = valuation n (coordinates n).R ^ q n := by
    rw [originalClusterS_value, (R_value n).2]
  have hw (d k : ℕ) (error : Extension n)
      (he : valuation n error ≤ valuation n (originalClusterExpansionParameter n a) ^ k)
      (hk : q n * d + k < q n * k) :
      valuation n (originalClusterS n ^ d * error) < 1 :=
    Ladic.valuation_weighted_ratio_tail_lt_one (valuation n) (originalClusterS n)
      (originalClusterExpansionParameter n a) error (valuation n (coordinates n).R)
      (q n) d k (R_value n).1 hs (originalClusterExpansionParameter_value n a) he hk
  exact ⟨hw _ _ _ (derivative_D_tail_bound _ n _ ht) (derivative_D_strict_threshold hn),
    hw _ _ _ (derivative_m_tail_bound _ n _ ht) (phase_l_tail_strict_threshold hn),
    hw _ _ _ (derivative_l_tail_bound _ n _ ht) (derivative_l_strict_threshold hn)⟩

theorem originalClusterFirstDerivative_recenterEstimate {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    valuation n (originalClusterS n ^ (2 * h n) *
      ((descentPhase n (originalClusterS n)).derivative.eval (originalClusterFirstChartPoint n eta a) /
        originalClusterS n ^ (3 * h n + 1) -
      originalClusterZeta n eta ^ (h n - 1) / originalClusterS n ^ h n *
        (1 - originalClusterExpansionParameter n a ^ h n))) < 1 := by
  have hsval : 1 < valuation n (originalClusterS n) := by
    rw [originalClusterS_value]
    exact (pole_value n).1
  have hs : originalClusterS n ≠ 0 := by
    intro he
    rw [he, map_zero] at hsval
    exact (not_lt_of_ge zero_le_one) hsval
  obtain ⟨hD, hm, hl⟩ := originalClusterFirstDerivative_weightedTailBounds hn a
  exact firstDerivativeRecenter_estimate (valuation n) hn (originalClusterS n)
    (originalClusterZeta n eta) (originalClusterR n a) hs hsval
    (originalClusterZeta_spec n eta) (originalClusterZeta_value n eta)
    (originalClusterR_lang n a) (originalClusterExpansionParameter_small n a).le hD hm hl

end Ree.LaurentTower
