/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateRationalDifferential
public import Ladic.RationalChartFunctionField

/-! Relative differentials for the rational intermediate quotient
coordinate on Q ≠ 0. The localization map to the rational function field
recovers the invariant coordinate. Scheme-chart identification is a
further step. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial

abbrev reeIntermediateChartRing (n : ℕ) :=
  Ladic.rationalChartRing (reeIntermediateCoordinate n).denom

abbrev reeIntermediateChartAlgebra (n : ℕ) :
    Algebra (PolynomialBase n) (reeIntermediateChartRing n) :=
  Ladic.rationalChartTargetAlgebra
    (reeIntermediateCoordinate n).num (reeIntermediateCoordinate n).denom

def reeIntermediateChartKaehlerEquiv (n : ℕ) :
    letI := reeIntermediateChartAlgebra n
    letI : Module (PolynomialBase n) (reeIntermediateChartRing n) := Algebra.toModule
    Ω[reeIntermediateChartRing n⁄PolynomialBase n] ≃ₗ[reeIntermediateChartRing n]
      reeIntermediateChartRing n ⧸ Ideal.span
        {Ladic.rationalChartPolynomialMap (reeIntermediateCoordinate n).denom
          (reeIntermediateWronskian n)} :=
  Ladic.rationalChartKaehlerEquiv
    (reeIntermediateCoordinate n).num (reeIntermediateCoordinate n).denom

theorem reeIntermediateChartKaehler_annihilator (n : ℕ) :
    letI := reeIntermediateChartAlgebra n
    letI : Module (PolynomialBase n) (reeIntermediateChartRing n) := Algebra.toModule
    Module.annihilator (reeIntermediateChartRing n)
      Ω[reeIntermediateChartRing n⁄PolynomialBase n] = Ideal.span
        {Ladic.rationalChartPolynomialMap (reeIntermediateCoordinate n).denom
          (reeIntermediateWronskian n)} :=
  Ladic.rationalChartKaehler_annihilator
    (reeIntermediateCoordinate n).num (reeIntermediateCoordinate n).denom

theorem reeIntermediateChart_coordinate (n : ℕ) :
    Ladic.rationalChartToFunctionField (reeIntermediateCoordinate n).denom
      (reeIntermediateCoordinate n).denom_ne_zero
      (Ladic.rationalChartCoordinate
        (reeIntermediateCoordinate n).num (reeIntermediateCoordinate n).denom) =
      reeIntermediateFieldEmbedding n RatFunc.X :=
  Ladic.rationalChartToFunctionField_num_denom (reeIntermediateCoordinate n)

theorem reeIntermediateChart_formallyUnramified_iff (n : ℕ) :
    letI := reeIntermediateChartAlgebra n
    letI : Module (PolynomialBase n) (reeIntermediateChartRing n) := Algebra.toModule
    Algebra.FormallyUnramified (PolynomialBase n) (reeIntermediateChartRing n) ↔
      IsUnit (Ladic.rationalChartPolynomialMap (reeIntermediateCoordinate n).denom
        (reeIntermediateWronskian n)) :=
  Ladic.rationalChart_formallyUnramified_iff
    (reeIntermediateCoordinate n).num (reeIntermediateCoordinate n).denom

end Ree.RationalEquationField
