/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.UnitGaussCoupledSignAction
import Ladic.UnitGaussGaussianChartIdentities
import Ree.OriginalLaurentQuadraticUnitGaussDisc
import Ree.OriginalLaurentQuadraticChartCoupledPhase
import Ree.OriginalLaurentQuadraticChartValuationInvolution

/-! The quadratic involution acts isometrically on the completed chart,
together with Z ↦ -Z. It preserves the original strict chart error and
its canonical uniformly convergent Artin--Schreier gauge. This is an
action on the completed disc, without a nearby-cycle claim. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
set_option autoImplicit false
variable {n : ℕ} (hn : 1 ≤ n) (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n)

def originalQuadraticCompletedChartInvolution :
    originalQuadraticUnitGaussRing hn eta a ≃+* originalQuadraticUnitGaussRing hn eta a :=
  unitGaussCoupledCompletionEquiv (originalQuadraticChartRealValuation hn eta a)
    (originalQuadraticChartInvolution hn eta a).toRingEquiv
    (originalQuadraticChartInvolution_preserves_real_valuation hn eta a)

theorem originalQuadraticCompletedChartInvolution_isometry :
    Isometry (originalQuadraticCompletedChartInvolution hn eta a) :=
  unitGaussCoupledCompletion_isometry (originalQuadraticChartRealValuation hn eta a)
    (originalQuadraticChartInvolution hn eta a).toRingEquiv
    (originalQuadraticChartInvolution_preserves_real_valuation hn eta a)

theorem originalQuadraticCompletedChartInvolution_error :
    originalQuadraticCompletedChartInvolution hn eta a (originalQuadraticUnitGaussError hn eta a) =
      originalQuadraticUnitGaussError hn eta a :=
  unitGaussCoupledCompletion_error_fixed (originalQuadraticChartRealValuation hn eta a)
    (originalQuadraticChartInvolution hn eta a).toRingEquiv
    (originalQuadraticChartInvolution_preserves_real_valuation hn eta a)
    (originalQuadraticChartPhase hn eta a) (originalQuadraticChartCoupledPhase_invariant hn eta a)

theorem originalQuadraticCompletedChartInvolution_gauge :
    originalQuadraticCompletedChartInvolution hn eta a
      (originalQuadraticUnitGaussSmallGauge hn eta a) = originalQuadraticUnitGaussSmallGauge hn eta a := by
  change unitGaussCoupledCompletionEquiv _ _ _ (smallFrobeniusASGauge _) = _
  rw [unitGaussCoupledCompletion_gauge _ _ _ _ (originalQuadraticUnitGaussError_strict hn eta a)]
  exact congrArg smallFrobeniusASGauge (originalQuadraticCompletedChartInvolution_error hn eta a)

theorem originalQuadraticCompletedChartInvolution_involutive :
    Function.Involutive (originalQuadraticCompletedChartInvolution hn eta a) := by
  apply unitGaussCoupledCompletion_involutive
  intro x
  exact AlgEquiv.congr_fun (originalQuadraticChartInvolution_involutive hn eta a) x

end Ree.LaurentTower
