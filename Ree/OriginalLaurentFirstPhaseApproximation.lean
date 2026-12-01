/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentClusterValues
import Ree.PhaseBinomialValuationBounds
import Ree.PhaseTailStrictThresholds
import Ree.PhaseDerivative
import Ladic.ValuationWeightedRatioTail
import Ree.PhaseTruncationValuation
import Mathlib.Tactic

/- Evaluate the source phase at its first approximation in the original
tower. All four discarded tails are proved strictly integral. -/
noncomputable section
namespace Ree.LaurentTower
open CoordinateChange Polynomial
set_option autoImplicit false

def originalClusterFirstChartPoint (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : Extension n :=
  originalClusterZeta n eta * (1 + originalClusterExpansionParameter n a)

def originalClusterFirstTruncatedPhase (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : Extension n :=
  originalClusterS n ^ Ree.a n * originalClusterZeta n eta ^ D n *
      phaseDTruncation n (originalClusterExpansionParameter n a) -
    originalClusterS n ^ (3 * h n + 2) * originalClusterZeta n eta ^ m n *
      phaseMTruncation n (originalClusterExpansionParameter n a) -
    originalClusterS n ^ (2 * h n + 1) * originalClusterZeta n eta ^ l n *
      phaseLTruncation n (originalClusterExpansionParameter n a) -
    originalClusterS n * originalClusterZeta n eta ^ e n *
      phaseETruncation (originalClusterExpansionParameter n a) +
    originalClusterS n ^ Ree.a n * originalClusterFirstChartPoint n eta a

theorem originalClusterFirstPhase_weightedTailBounds {n : ℕ} (hn : 1 ≤ n)
    (a : FiniteConstants n) :
    valuation n (originalClusterS n ^ Ree.a n *
      ((1 + originalClusterExpansionParameter n a) ^ D n -
        phaseDTruncation n (originalClusterExpansionParameter n a))) < 1 ∧
    valuation n (originalClusterS n ^ (3 * h n + 2) *
      ((1 + originalClusterExpansionParameter n a) ^ m n -
        phaseMTruncation n (originalClusterExpansionParameter n a))) < 1 ∧
    valuation n (originalClusterS n ^ (2 * h n + 1) *
      ((1 + originalClusterExpansionParameter n a) ^ l n -
        phaseLTruncation n (originalClusterExpansionParameter n a))) < 1 ∧
    valuation n (originalClusterS n *
      ((1 + originalClusterExpansionParameter n a) ^ e n -
        phaseETruncation (originalClusterExpansionParameter n a))) < 1 := by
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
  refine ⟨hw _ _ _ (phase_D_tail_bound _ n _ ht) (phase_D_tail_strict_threshold hn),
    hw _ _ _ (phase_m_tail_bound _ hn _ ht) (phase_m_tail_strict_threshold hn),
    hw _ _ _ (phase_l_tail_bound _ n _ ht) (phase_l_tail_strict_threshold hn), ?_⟩
  simpa only [pow_one] using
    hw 1 (3 * h n) _ (phase_e_tail_bound _ n _ ht) (phase_e_tail_strict_threshold hn)

theorem originalClusterFirstPhase_approximation {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    valuation n ((descentPhase n (originalClusterS n)).eval (originalClusterFirstChartPoint n eta a) -
      originalClusterFirstTruncatedPhase n eta a) < 1 := by
  obtain ⟨hD, hm, hl, he⟩ := originalClusterFirstPhase_weightedTailBounds hn a
  exact phaseTruncation_valuation_bound (valuation n) n (originalClusterS n)
    (originalClusterZeta n eta) (originalClusterExpansionParameter n a)
    (originalClusterZeta_value n eta) hD hm hl he

end Ree.LaurentTower
