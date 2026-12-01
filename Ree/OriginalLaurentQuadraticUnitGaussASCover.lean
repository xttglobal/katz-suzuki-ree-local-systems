/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentQuadraticUnitGaussDisc
import Ladic.CubicASScalarRingHom
import Ladic.CompletedCubicGaussianASChart
import Ree.OriginalLaurentQuadraticChartNormalization
import Ree.OriginalLaurentQuadraticChartRealValuation

/-! The full original critical chart becomes the Gaussian
Artin--Schreier cover in the unit Gauss-norm completion. Strict
coefficient estimates prove uniform convergence of the gauge; the
original scalar AS root supplies the retained first-field scalar. The
isomorphism commutes with every original cubic deck element. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
set_option autoImplicit false
variable {n : ℕ} (hn : 1 ≤ n) (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n)
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def originalQuadraticUnitGaussScalarRoot : originalQuadraticChartField hn eta a :=
  Classical.choose (originalQuadraticChartScalarClassASRoot hn eta a)

private theorem scalarRoot_equation :
    originalQuadraticUnitGaussScalarRoot hn eta a ^ 3 - originalQuadraticUnitGaussScalarRoot hn eta a =
      (descentPhase n (originalQuadraticChartS hn eta a)).eval (originalQuadraticChartCenter hn eta a) -
        algebraMap (firstField n) (originalQuadraticChartField hn eta a) (originalFirstScalarClass n eta a) :=
  Classical.choose_spec (originalQuadraticChartScalarClassASRoot hn eta a)

def originalQuadraticUnitGaussFullPhase : originalQuadraticUnitGaussRing hn eta a :=
  originalQuadraticUnitGaussEmbedding hn eta a
    ((descentPhase n (originalQuadraticChartS hn eta a)).comp
      (C (originalQuadraticChartCenter hn eta a) + C (originalQuadraticChartScale hn eta a) * X))

def originalQuadraticUnitGaussReducedPhase : originalQuadraticUnitGaussRing hn eta a :=
  originalQuadraticUnitGaussEmbedding hn eta a
    (X ^ 2 + C (algebraMap (firstField n) (originalQuadraticChartField hn eta a)
      (originalFirstScalarClass n eta a)))

def originalQuadraticUnitGaussFullGauge : originalQuadraticUnitGaussRing hn eta a :=
  originalQuadraticUnitGaussSmallGauge hn eta a +
    originalQuadraticUnitGaussEmbedding hn eta a (C (originalQuadraticUnitGaussScalarRoot hn eta a))

def originalQuadraticCompletedCubicASChart :
    CompletedCubicGaussianASChart (originalQuadraticUnitGaussEmbedding hn eta a) where
  phase := descentPhase n (originalQuadraticChartS hn eta a)
  center := originalQuadraticChartCenter hn eta a
  scale := originalQuadraticChartScale hn eta a
  scalar := algebraMap (firstField n) (originalQuadraticChartField hn eta a) (originalFirstScalarClass n eta a)
  scalarRoot := originalQuadraticUnitGaussScalarRoot hn eta a
  smallGauge := originalQuadraticUnitGaussSmallGauge hn eta a
  scalar_equation := scalarRoot_equation hn eta a
  small_equation := originalQuadraticUnitGaussSmallGauge_equation hn eta a

theorem originalQuadraticUnitGaussFullGauge_equation :
    originalQuadraticUnitGaussFullGauge hn eta a ^ 3 - originalQuadraticUnitGaussFullGauge hn eta a =
      originalQuadraticUnitGaussFullPhase hn eta a - originalQuadraticUnitGaussReducedPhase hn eta a :=
  (originalQuadraticCompletedCubicASChart hn eta a).equation

def originalQuadraticUnitGaussASCoverEquiv :
    PrimeASAlgebra 3 (originalQuadraticUnitGaussFullPhase hn eta a) ≃ₐ[originalQuadraticUnitGaussRing hn eta a]
      PrimeASAlgebra 3 (originalQuadraticUnitGaussReducedPhase hn eta a) :=
  (originalQuadraticCompletedCubicASChart hn eta a).coverEquiv

theorem originalQuadraticUnitGaussASCoverEquiv_deck (d : ZMod 3) :
    (originalQuadraticUnitGaussASCoverEquiv hn eta a).toAlgHom.comp
      (primeASDeck 3 (originalQuadraticUnitGaussFullPhase hn eta a) d) =
    (primeASDeck 3 (originalQuadraticUnitGaussReducedPhase hn eta a) d).comp
      (originalQuadraticUnitGaussASCoverEquiv hn eta a).toAlgHom :=
  (originalQuadraticCompletedCubicASChart hn eta a).coverEquiv_deck d

end Ree.LaurentTower
