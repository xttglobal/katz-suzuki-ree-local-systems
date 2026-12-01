/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NormedCharacteristicThreeASGauge
import Ladic.ValuationPolynomialUnitGaussCompletion
import Ree.OriginalLaurentQuadraticChartNormalization
import Ree.OriginalLaurentQuadraticChartRealValuation

/-! The unit Gauss completed disc, strict normalized chart error and
canonical uniformly convergent small AS gauge. These inputs are
independent of the retained scalar AS cover. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
set_option autoImplicit false
variable {n : ℕ} (hn : 1 ≤ n) (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n)
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev originalQuadraticUnitGaussRing :=
  unitGaussCompletion (originalQuadraticChartRealValuation hn eta a)

def originalQuadraticUnitGaussEmbedding :
    (originalQuadraticChartField hn eta a)[X] →+* originalQuadraticUnitGaussRing hn eta a :=
  polynomialUnitGaussEmbedding (originalQuadraticChartRealValuation hn eta a)

def originalQuadraticUnitGaussError : originalQuadraticUnitGaussRing hn eta a :=
  originalQuadraticUnitGaussEmbedding hn eta a (originalQuadraticChartPhase hn eta a - X ^ 2)

theorem originalQuadraticUnitGaussError_strict :
    ‖originalQuadraticUnitGaussError hn eta a‖ < 1 :=
  polynomialUnitGaussEmbedding_strict (originalQuadraticChartRealValuation hn eta a) _
    (fun i => (originalQuadraticChartRealValuation_strict hn eta a _).mpr
      (originalQuadraticChartPhase_error_coeff_small hn eta a i))

def originalQuadraticUnitGaussSmallGauge : originalQuadraticUnitGaussRing hn eta a :=
  smallFrobeniusASGauge (originalQuadraticUnitGaussError hn eta a)

theorem originalQuadraticUnitGaussSmallGauge_equation :
    originalQuadraticUnitGaussSmallGauge hn eta a ^ 3 - originalQuadraticUnitGaussSmallGauge hn eta a =
      originalQuadraticUnitGaussError hn eta a :=
  smallFrobeniusASGauge_equation _ (originalQuadraticUnitGaussError_strict hn eta a)

theorem originalQuadraticUnitGaussSmallGauge_strict :
    ‖originalQuadraticUnitGaussSmallGauge hn eta a‖ < 1 :=
  (smallFrobeniusASGauge_norm _ (originalQuadraticUnitGaussError_strict hn eta a)
    (unitGaussCompletion_norm_nonarchimedean (originalQuadraticChartRealValuation hn eta a))).trans_lt
      (originalQuadraticUnitGaussError_strict hn eta a)

end Ree.LaurentTower
