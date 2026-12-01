/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentQuadraticChartCoordinates
import Ree.OriginalLaurentExactCenterScalarRoot
import Ree.QuadraticChartPhaseNormalization
import Ree.PhaseEvaluationRingHom

/- The chart at every source centre: zero constant and linear terms,
quadratic coefficient one, and strictly integral higher coefficients in
a finite valued quadratic extension. -/
noncomputable section
namespace Ree.LaurentTower
open Polynomial
set_option autoImplicit false

theorem originalQuadraticChartCenter_isRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    (descentPhase n (originalQuadraticChartS hn eta a)).derivative.eval
      (originalQuadraticChartCenter hn eta a) = 0 := by
  exact derivativePhaseRoot_map
    (algebraMap (firstField n) (originalQuadraticChartField hn eta a)) n
    (originalFirstClusterS n) (originalExactCriticalCenter hn eta a)
    (originalExactCriticalCenter_isRoot hn eta a)

theorem originalQuadraticChartPhase_low_coefficients {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    (originalQuadraticChartPhase hn eta a).coeff 0 = 0 ∧
      (originalQuadraticChartPhase hn eta a).coeff 1 = 0 ∧
      (originalQuadraticChartPhase hn eta a).coeff 2 = 1 :=
  quadraticChartPhase_low_coefficients hn _ _ _ (originalQuadraticChartCenter_isRoot hn eta a)
    (originalQuadraticChartScale_normalizes hn eta a)

theorem originalQuadraticChartPhase_error_coeff_small {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) (i : ℕ) :
    originalQuadraticChartValuation hn eta a
      ((originalQuadraticChartPhase hn eta a - X ^ 2).coeff i) < 1 :=
  quadraticChartPhase_error_coeff_small (originalQuadraticChartValuation hn eta a) hn _ _ _
    (originalQuadraticChart_pole_value_gt_one hn eta a)
    (originalQuadraticChart_center_value hn eta a)
    (originalQuadraticChartScale_squared_value hn eta a)
    (originalQuadraticChartCenter_isRoot hn eta a) (originalQuadraticChartScale_normalizes hn eta a) i

theorem originalQuadraticChartScalarClassASRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    ∃ z : originalQuadraticChartField hn eta a, z ^ 3 - z =
      (descentPhase n (originalQuadraticChartS hn eta a)).eval (originalQuadraticChartCenter hn eta a) -
        algebraMap (firstField n) (originalQuadraticChartField hn eta a) (originalFirstScalarClass n eta a) := by
  obtain ⟨z, hz⟩ := originalExactCriticalCenter_scalarClassASRoot hn eta a
  let phi : firstField n →+* originalQuadraticChartField hn eta a :=
    algebraMap (firstField n) (originalQuadraticChartField hn eta a)
  refine ⟨phi z, ?_⟩
  have he := congrArg phi hz
  simp only [map_sub, map_pow] at he
  exact he.trans (congrArg (fun w => w - phi (originalFirstScalarClass n eta a))
    (descentPhase_eval_map phi n (originalFirstClusterS n) (originalExactCriticalCenter hn eta a)))

end Ree.LaurentTower
