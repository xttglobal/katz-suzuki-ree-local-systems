/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstCoordinatePoleBase
import Ree.OriginalLaurentCriticalCentersOriginalExhaustion
import Ree.OriginalLaurentCriticalCenterDiscs

/- The complete statement on the Ree critical centres (Supplement D, §2):
degree-q field, exact simple roots, quantitative distance, exhaustion and
disjoint radius-(3h+2)/2 discs expressed without adjoining a value-group
square root. -/
namespace Ree.LaurentTower
open Polynomial
set_option autoImplicit false

theorem originalLaurentFullCriticalCenters {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank (OriginalPoleBase n) (firstField n) = q n ∧
    (descentPhase n (originalClusterS n)).derivative.roots.card = q n * (q n - 1) ∧
    (descentPhase n (originalFirstClusterS n)).derivative.roots.card = q n * (q n - 1) ∧
    (descentPhase n (originalFirstClusterS n)).derivative.Splits ∧
    Function.Injective (fun p : (FiniteConstants n)ˣ × FiniteConstants n =>
      originalExactCriticalCenter hn p.1 p.2) ∧
    (∀ eta : (FiniteConstants n)ˣ, ∀ a : FiniteConstants n,
      (descentPhase n (originalFirstClusterS n)).derivative.eval
        (originalExactCriticalCenter hn eta a) = 0 ∧
      (descentPhase n (originalFirstClusterS n)).derivative.rootMultiplicity
        (originalExactCriticalCenter hn eta a) = 1 ∧
      firstCoordinateValuation n
        (originalExactCriticalCenter hn eta a - originalFirstRecenterPoint n eta a) ≤
        valuation n (coordinates n).R ^ h n /
          valuation n (originalClusterS n) ^ (2 * h n + 1)) ∧
    (∀ x : firstField n,
      (descentPhase n (originalFirstClusterS n)).derivative.eval x = 0 →
      ∃ eta : (FiniteConstants n)ˣ, ∃ a : FiniteConstants n,
        x = originalExactCriticalCenter hn eta a) ∧
    (∀ x : Extension n,
      (descentPhase n (originalClusterS n)).derivative.eval x = 0 →
      (descentPhase n (originalClusterS n)).derivative.rootMultiplicity x = 1 ∧
        ∃ eta : (FiniteConstants n)ˣ, ∃ a : FiniteConstants n,
          x = ((originalExactCriticalCenter hn eta a : firstField n) : Extension n)) ∧
    (∀ p r : (FiniteConstants n)ˣ × FiniteConstants n, p ≠ r →
      Disjoint
        {w : firstField n | firstCoordinateValuation n (w - originalExactCriticalCenter hn p.1 p.2) ^ 2 ≤
          1 / firstCoordinateValuation n (originalFirstClusterS n) ^ (3 * h n + 2)}
        {w : firstField n | firstCoordinateValuation n (w - originalExactCriticalCenter hn r.1 r.2) ^ 2 ≤
          1 / firstCoordinateValuation n (originalFirstClusterS n) ^ (3 * h n + 2)}) := by
  have hcard : (descentPhase n (originalFirstClusterS n)).derivative.roots.card =
      q n * (q n - 1) := by
    rw [originalExactCriticalCenter_roots hn]
    exact originalExactCriticalCenterFinset_card hn
  have hcardOriginal : (descentPhase n (originalClusterS n)).derivative.roots.card =
      q n * (q n - 1) := by
    rw [originalExactCriticalCenter_original_roots hn]
    exact originalExactCriticalCenterOriginalFinset_card hn
  exact ⟨originalPoleBaseFirst_degree n, hcardOriginal, hcard, originalExactCriticalCenter_splits hn,
    originalExactCriticalCenter_pair_injective hn,
    fun eta a => ⟨originalExactCriticalCenter_isRoot hn eta a,
      originalExactCriticalCenter_rootMultiplicity hn eta a,
      originalExactCriticalCenter_distance hn eta a⟩,
    fun x hx => originalExactCriticalCenter_exhausts hn x hx,
    fun x hx => ⟨originalCriticalRoot_original_rootMultiplicity hn x hx,
      originalExactCriticalCenter_original_exhausts hn x hx⟩,
    fun p r hne => originalExactCriticalCenter_squaredDiscs_disjoint hn p r hne⟩

end Ree.LaurentTower
