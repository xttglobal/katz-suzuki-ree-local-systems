/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateAtlasSeparability
public import Ladic.RationalChartLocalLength

/-! At a chart point over source coordinate c, the local relative
differential module has length equal to the chart Wronskian multiplicity. The
Wronskian nonvanishing is discharged for all four quotient charts. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

theorem reeIntermediateAtlasLocalKaehler_length (n : ℕ) (s t : Bool)
    (p : PrimeSpectrum (reeIntermediateAtlasRing n s t)) (c : LaurentTower.Constants n)
    (hp : p.asIdeal.comap
      (Ladic.rationalChartPolynomialMap (reeIntermediateAtlasCoordinate n s t).denom).toRingHom =
        Ladic.polynomialPointIdeal c) :
    Module.length (Ladic.rationalChartLocalRing (reeIntermediateAtlasCoordinate n s t).denom p)
      (Ladic.rationalChartLocalDifferentials (reeIntermediateAtlasCoordinate n s t).num
        (reeIntermediateAtlasCoordinate n s t).denom p) =
      ((Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t)).rootMultiplicity c : ℕ∞) :=
  Ladic.rationalChartLocalKaehler_length _ _ (reeIntermediateAtlasCoordinate n s t).denom_ne_zero
    p c hp (reeIntermediateAtlasWronskian_ne_zero n s t)

theorem reeIntermediateAtlasLocalKaehler_annihilator (n : ℕ) (s t : Bool)
    (p : PrimeSpectrum (reeIntermediateAtlasRing n s t)) (c : LaurentTower.Constants n)
    (hp : p.asIdeal.comap
      (Ladic.rationalChartPolynomialMap (reeIntermediateAtlasCoordinate n s t).denom).toRingHom =
        Ladic.polynomialPointIdeal c) :
    Module.annihilator (Ladic.rationalChartLocalRing (reeIntermediateAtlasCoordinate n s t).denom p)
      (Ladic.rationalChartLocalDifferentials (reeIntermediateAtlasCoordinate n s t).num
        (reeIntermediateAtlasCoordinate n s t).denom p) =
      IsLocalRing.maximalIdeal
        (Ladic.rationalChartLocalRing (reeIntermediateAtlasCoordinate n s t).denom p) ^
          (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t)).rootMultiplicity c :=
  Ladic.rationalChartLocalKaehler_annihilator _ _ (reeIntermediateAtlasCoordinate n s t).denom_ne_zero
    p c hp (reeIntermediateAtlasWronskian_ne_zero n s t)

end Ree.RationalEquationField
