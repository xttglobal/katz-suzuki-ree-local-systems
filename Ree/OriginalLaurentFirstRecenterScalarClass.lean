/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstScalarClassPrimitive
import Ree.OriginalLaurentCriticalLiftPolynomial
import Ree.OriginalLaurentFirstCoordinateIntegralASRoot
import Ree.OriginalLaurentRecenterPhaseScalarRoot
import Ree.PhaseEvaluationRingHom
import Mathlib.Tactic

noncomputable section
namespace Ree.LaurentTower
open Polynomial
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def originalFirstClusterLambda (n : ℕ) (eta : (FiniteConstants n)ˣ) : firstField n :=
  ⟨originalClusterLambda n eta,
    (firstField n).neg_mem ((firstField n).mul_mem
      ((firstField n).toSubfield.pow_mem (originalClusterNativeDelta_mem_firstField n) (3 * h n + 1))
      ((firstField n).toSubfield.pow_mem (originalFiniteConstant_mem_firstField n eta.val) (h n)))⟩

def originalFirstScalarClass (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : firstField n :=
  originalFirstClusterLambda n eta *
    (⟨(coordinates n).R + constantEmbedding n a,
      (firstField n).add_mem (originalR_mem_firstField n)
        (originalFiniteConstant_mem_firstField n a)⟩ : firstField n) ^ (2 * h n) *
    (⟨pole n, originalPole_mem_firstField n⟩ : firstField n)

theorem originalClusterRecenter_fullPolarError {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    valuation n ((descentPhase n (originalClusterS n)).eval
      (originalClusterRecenterChartPoint n eta a) - originalClusterFullPolarScalar n eta a) < 1 := by
  have ht := (valuation n).map_add_lt (originalClusterRecenter_phaseCorrection hn eta a)
    (originalClusterFirstPhase_polar_error hn eta a)
  have he : ((descentPhase n (originalClusterS n)).eval (originalClusterRecenterChartPoint n eta a) -
      (descentPhase n (originalClusterS n)).eval (originalClusterFirstChartPoint n eta a) +
      originalClusterZeta n eta ^ (2 * h n - 1) * originalClusterR n a ^ (q n * h n)) +
      ((descentPhase n (originalClusterS n)).eval (originalClusterFirstChartPoint n eta a) -
        originalClusterPreFrobeniusScalar n eta a ^ q n) =
      (descentPhase n (originalClusterS n)).eval (originalClusterRecenterChartPoint n eta a) -
        originalClusterFullPolarScalar n eta a := by
    rw [originalClusterPreFrobeniusScalar_pow_q]
    dsimp only [originalClusterFullPolarScalar]
    ring
  rwa [he] at ht

/-- The source scalar identity already holds in the degree-q field at the
prescribed approximation. Its primitive contains no U or V. -/
theorem originalFirstRecenterScalarClassASRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    ∃ z : firstField n, z ^ 3 - z =
      (descentPhase n (originalFirstClusterS n)).eval (originalFirstRecenterPoint n eta a) -
        originalFirstScalarClass n eta a := by
  let p : firstField n := ⟨originalClusterScalarClassPrimitive n eta a,
    originalClusterScalarClassPrimitive_mem_firstField n eta a⟩
  let b := (descentPhase n (originalFirstClusterS n)).eval (originalFirstRecenterPoint n eta a) -
    originalFirstScalarClass n eta a - (p ^ 3 - p)
  have he : (b : Extension n) =
      (descentPhase n (originalClusterS n)).eval (originalClusterRecenterChartPoint n eta a) -
        originalClusterFullPolarScalar n eta a := by
    change ((firstField n).subtype ((descentPhase n (originalFirstClusterS n)).eval
      (originalFirstRecenterPoint n eta a))) -
      originalClusterLambda n eta * ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n -
      (originalClusterScalarClassPrimitive n eta a ^ 3 -
        originalClusterScalarClassPrimitive n eta a) = _
    have hphase := descentPhase_eval_map (firstField n).subtype n
      (originalFirstClusterS n) (originalFirstRecenterPoint n eta a)
    change (firstField n).subtype ((descentPhase n (originalFirstClusterS n)).eval
      (originalFirstRecenterPoint n eta a)) =
      (descentPhase n (originalClusterS n)).eval (originalClusterRecenterChartPoint n eta a) at hphase
    rw [hphase, originalClusterScalarClassPrimitive_equation]
    ring
  have hb : firstCoordinateValuation n b ≤ 1 := by
    change valuation n (b : Extension n) ≤ 1
    rw [he]
    exact (originalClusterRecenter_fullPolarError hn eta a).le
  obtain ⟨u, hu, _⟩ := originalFirstCoordinateIntegralASRoot n b hb
  refine ⟨u + p, ?_⟩
  rw [add_pow_char]
  dsimp only [b] at hu
  linear_combination hu

end Ree.LaurentTower
