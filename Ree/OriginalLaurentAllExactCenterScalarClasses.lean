/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentExactCenterScalarRoot
import Ree.OriginalLaurentCriticalCentersOriginalExhaustion

noncomputable section
namespace Ree.LaurentTower

/-- Every exact critical centre of the original phase has the full source
AS class, with the coboundary primitive in the same degree-q field. The
statement quantifies over all roots in the original large tower. -/
theorem originalAllExactCriticalCenter_scalarClassASRoot {n : ℕ} (hn : 1 ≤ n)
    (c : Extension n)
    (hc : (descentPhase n (originalClusterS n)).derivative.eval c = 0) :
    ∃ eta : (FiniteConstants n)ˣ, ∃ a : FiniteConstants n, ∃ z : firstField n,
      c = (originalExactCriticalCenter hn eta a : Extension n) ∧
      (z : Extension n) ^ 3 - (z : Extension n) =
        (descentPhase n (originalClusterS n)).eval c -
          originalClusterLambda n eta *
            ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n := by
  obtain ⟨eta, a, he⟩ := originalExactCriticalCenter_original_exhausts hn c hc
  obtain ⟨z, hz⟩ := originalExactCriticalCenter_scalarClassASRoot hn eta a
  refine ⟨eta, a, z, he, ?_⟩
  have hr := congrArg (firstField n).subtype hz
  change (z : Extension n) ^ 3 - (z : Extension n) =
    (firstField n).subtype ((descentPhase n (originalFirstClusterS n)).eval
      (originalExactCriticalCenter hn eta a)) -
      originalClusterLambda n eta * ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n at hr
  have hp := descentPhase_eval_map (firstField n).subtype n
    (originalFirstClusterS n) (originalExactCriticalCenter hn eta a)
  change (firstField n).subtype ((descentPhase n (originalFirstClusterS n)).eval
    (originalExactCriticalCenter hn eta a)) =
    (descentPhase n (originalClusterS n)).eval
      (originalExactCriticalCenter hn eta a : Extension n) at hp
  rw [hp, ← he] at hr
  exact hr

end Ree.LaurentTower
