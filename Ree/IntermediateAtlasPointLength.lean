/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateAtlasLocalLength
public import Ladic.RationalChartPoints

/-! Explicit closed coordinate points of the quotient atlas. Every source
coordinate, including zero in the inverse chart, is covered by a target chart,
with local differential length equal to root multiplicity. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry Polynomial

theorem reeIntermediateAtlas_coordinate_covered (n : ℕ) (s : Bool)
    (c : LaurentTower.Constants n) :
    ∃ t : Bool, (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0 := by
  obtain ⟨t, ht⟩ := reeIntermediateAtlas_denominators_cover n s
    ⟨Ladic.polynomialPointIdeal c, inferInstance⟩
  refine ⟨t, fun hz => ht ?_⟩
  change (reeIntermediateAtlasCoordinate n s t).denom ∈ Ideal.span {X - C c}
  rw [← Polynomial.ker_evalRingHom, RingHom.mem_ker]
  exact hz

def reeIntermediateAtlasPoint (n : ℕ) (s t : Bool) (c : LaurentTower.Constants n)
    (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    PrimeSpectrum (reeIntermediateAtlasRing n s t) :=
  Ladic.rationalChartPoint (reeIntermediateAtlasCoordinate n s t).denom c hc

theorem reeIntermediateAtlasPoint_source (n : ℕ) (s t : Bool) (c : LaurentTower.Constants n)
    (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    reeIntermediateAtlasSource n s t (reeIntermediateAtlasPoint n s t c hc) =
      baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩ := by
  change baseCoordinateChart n s
    (PrimeSpectrum.comap (Ladic.rationalChartPolynomialMap
      (reeIntermediateAtlasCoordinate n s t).denom).toRingHom
        (reeIntermediateAtlasPoint n s t c hc)) = _
  apply congrArg (baseCoordinateChart n s)
  apply PrimeSpectrum.ext
  exact Ladic.rationalChartPoint_under (reeIntermediateAtlasCoordinate n s t).denom c hc

theorem reeIntermediateAtlasPointKaehler_length (n : ℕ) (s t : Bool)
    (c : LaurentTower.Constants n)
    (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    Module.length
      (Ladic.rationalChartLocalRing (reeIntermediateAtlasCoordinate n s t).denom
        (reeIntermediateAtlasPoint n s t c hc))
      (Ladic.rationalChartLocalDifferentials (reeIntermediateAtlasCoordinate n s t).num
        (reeIntermediateAtlasCoordinate n s t).denom (reeIntermediateAtlasPoint n s t c hc)) =
        ((Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t)).rootMultiplicity c : ℕ∞) :=
  Ladic.rationalChartPointKaehler_length _ _ c hc (reeIntermediateAtlasWronskian_ne_zero n s t)

theorem reeIntermediateAtlasInfinity_length_exists (n : ℕ) :
    ∃ t : Bool, ∃ hc : (reeIntermediateAtlasCoordinate n true t).denom.eval 0 ≠ 0,
      Module.length
        (Ladic.rationalChartLocalRing (reeIntermediateAtlasCoordinate n true t).denom
          (reeIntermediateAtlasPoint n true t 0 hc))
        (Ladic.rationalChartLocalDifferentials (reeIntermediateAtlasCoordinate n true t).num
          (reeIntermediateAtlasCoordinate n true t).denom (reeIntermediateAtlasPoint n true t 0 hc)) =
          ((Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n true t)).rootMultiplicity 0 : ℕ∞) := by
  obtain ⟨t, hc⟩ := reeIntermediateAtlas_coordinate_covered n true 0
  exact ⟨t, hc, reeIntermediateAtlasPointKaehler_length n true t 0 hc⟩

end Ree.RationalEquationField
