/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossOverlapCoordinates
import ReeFourierGrossTotalGauge

/-! The original integration coordinate and both relative torsor roots
on the compactification's common affine open. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial
open Ree.InfinityChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]
variable (n : ℕ) (s : Kˣ)
private abbrev A := LaurentPolynomial (LaurentPolynomial F)
private abbrev R := LaurentPolynomial K
private abbrev Q := QuadraticKummerAlgebra (quadraticParameter (F := F) n : A (F := F))
private abbrev Y := PrimeASAlgebra 3 (cubicParameter (F := F) n)

def localQuadraticTotalRingMap : Q (F := F) n →+* OriginalLocalFourierQuadraticLaurentAlgebra s :=
  quadBaseGaugeMap (localIntegrationMap (F := F) n s)
    (quadraticParameter (F := F) n) (localQ s) (localR (K := K) n)
    (localIntegration_quadratic (F := F) n s).symm

def localCubicTotalRingMap : Y (F := F) n →+* PrimeASAlgebra 3 (localAS n s) :=
  cubicBaseGaugeExplicit (localIntegrationMap (F := F) n s)
    (cubicParameter (F := F) n) (localAS n s) (localIntegration_cubic (F := F) n s).symm

theorem localQuadraticTotalRingMap_root :
    localQuadraticTotalRingMap (F := F) n s
      (quadraticKummerGenerator (quadraticParameter (F := F) n : A (F := F))) =
    algebraMap (R (K := K)) (OriginalLocalFourierQuadraticLaurentAlgebra s)
      (↑(localR (K := K) n) : R (K := K)) *
        quadraticKummerGenerator (localQ s : R (K := K)) := by
  letI := (localIntegrationMap (F := F) n s).toAlgebra
  unfold localQuadraticTotalRingMap
  exact quadBaseGauge_root (quadraticParameter (F := F) n) (localQ s) (localR (K := K) n)
    (localIntegration_quadratic (F := F) n s).symm

theorem localCubicTotalRingMap_root :
    localCubicTotalRingMap (F := F) n s (primeASGenerator 3 (cubicParameter (F := F) n)) =
      primeASGenerator 3 (localAS n s) := by
  exact cubicBaseGaugeExplicit_root (localIntegrationMap (F := F) n s) (cubicParameter (F := F) n) (localAS n s)
    (localIntegration_cubic (F := F) n s).symm

theorem localQuadraticTotalRingMap_base (z : A (F := F)) :
    localQuadraticTotalRingMap (F := F) n s (algebraMap (A (F := F)) (Q (F := F) n) z) =
      algebraMap (R (K := K)) (OriginalLocalFourierQuadraticLaurentAlgebra s)
        (localIntegrationMap (F := F) n s z) := by
  letI := (localIntegrationMap (F := F) n s).toAlgebra
  unfold localQuadraticTotalRingMap
  exact quadBaseGauge_base (quadraticParameter (F := F) n) (localQ s) (localR (K := K) n)
    (localIntegration_quadratic (F := F) n s).symm z

theorem localCubicTotalRingMap_base (z : A (F := F)) :
    localCubicTotalRingMap (F := F) n s (algebraMap (A (F := F)) (Y (F := F) n) z) =
      algebraMap (R (K := K)) (PrimeASAlgebra 3 (localAS n s))
        (localIntegrationMap (F := F) n s z) := by
  exact cubicBaseGaugeExplicit_base (localIntegrationMap (F := F) n s) (cubicParameter (F := F) n) (localAS n s)
    (localIntegration_cubic (F := F) n s).symm z

end Ree.FourierGrossStalk
