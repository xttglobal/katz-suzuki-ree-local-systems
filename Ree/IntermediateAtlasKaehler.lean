/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateAtlasCover
public import Ladic.RationalChartUnramified

/-! Relative cotangent presentations and exact unramified loci on all
four charts of the intermediate cover, including infinity. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

abbrev reeIntermediateAtlasAlgebra (n : ℕ) (s t : Bool) :
    Algebra (PolynomialBase n) (reeIntermediateAtlasRing n s t) :=
  Ladic.rationalChartTargetAlgebra (reeIntermediateAtlasCoordinate n s t).num
    (reeIntermediateAtlasCoordinate n s t).denom

def reeIntermediateAtlasJacobian (n : ℕ) (s t : Bool) : reeIntermediateAtlasRing n s t :=
  Ladic.rationalChartPolynomialMap (reeIntermediateAtlasCoordinate n s t).denom
    (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t))

def reeIntermediateAtlasKaehlerEquiv (n : ℕ) (s t : Bool) :
    letI := reeIntermediateAtlasAlgebra n s t
    letI : Module (PolynomialBase n) (reeIntermediateAtlasRing n s t) := Algebra.toModule
    Ω[reeIntermediateAtlasRing n s t⁄PolynomialBase n] ≃ₗ[reeIntermediateAtlasRing n s t]
      reeIntermediateAtlasRing n s t ⧸ Ideal.span {reeIntermediateAtlasJacobian n s t} :=
  Ladic.rationalChartKaehlerEquiv (reeIntermediateAtlasCoordinate n s t).num
    (reeIntermediateAtlasCoordinate n s t).denom

theorem reeIntermediateAtlasKaehler_annihilator (n : ℕ) (s t : Bool) :
    letI := reeIntermediateAtlasAlgebra n s t
    letI : Module (PolynomialBase n) (reeIntermediateAtlasRing n s t) := Algebra.toModule
    Module.annihilator (reeIntermediateAtlasRing n s t)
      Ω[reeIntermediateAtlasRing n s t⁄PolynomialBase n] =
        Ideal.span {reeIntermediateAtlasJacobian n s t} :=
  Ladic.rationalChartKaehler_annihilator (reeIntermediateAtlasCoordinate n s t).num
    (reeIntermediateAtlasCoordinate n s t).denom

theorem reeIntermediateAtlas_unramifiedLocus (n : ℕ) (s t : Bool) :
    letI := reeIntermediateAtlasAlgebra n s t
    letI : Module (PolynomialBase n) (reeIntermediateAtlasRing n s t) := Algebra.toModule
    Algebra.unramifiedLocus (PolynomialBase n) (reeIntermediateAtlasRing n s t) =
      (PrimeSpectrum.basicOpen (reeIntermediateAtlasJacobian n s t) : Set _) :=
  Ladic.rationalChart_unramifiedLocus (reeIntermediateAtlasCoordinate n s t).num
    (reeIntermediateAtlasCoordinate n s t).denom

end Ree.RationalEquationField
