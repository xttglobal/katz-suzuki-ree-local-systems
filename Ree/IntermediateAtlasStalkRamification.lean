/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalStalkRamification
public import Ree.IntermediateStalkRamification
public import Ree.IntermediateAtlasPointLength
public import Ree.IntermediateNormalizationStalkRamification

/-! The rational atlas index and the normalization index are indices of
the same scheme stalk map. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeIntermediateCurve_stalk_ramification_atlas (n : ℕ) (s t : Bool)
    (c : LaurentTower.Constants n)
    (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) =
        reeIntermediateAtlasRamificationIndex n s t c hc := by
  have he := Ladic.schemeStalkRamificationIndex_chart (reeIntermediateCurve n)
    (reeIntermediateAtlasMap n s t) (reeIntermediateAtlasSource n s t)
    (baseCoordinateChart n t) (reeIntermediateAtlas_factor n s t)
    (reeIntermediateAtlasPoint n s t c hc)
  have hs := congrArg (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n))
    (reeIntermediateAtlasPoint_source n s t c hc)
  exact hs.symm.trans (he.trans (Ladic.rationalSchemeStalkRamificationIndex
    (reeIntermediateAtlasCoordinate n s t).num
    (reeIntermediateAtlasCoordinate n s t).denom
    (reeIntermediateAtlasPoint n s t c hc)))

theorem reeIntermediateNormalization_atlas_ramification (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateNormalization n)) (s t : Bool)
    (c : LaurentTower.Constants n)
    (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0)
    (hQ : reeIntermediateNormalizationChart n Q =
      baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) :
    Q.asIdeal.ramificationIdx (reeQuotientPolynomialRing n) =
      reeIntermediateAtlasRamificationIndex n s t c hc :=
  (reeIntermediateNormalization_stalk_ramification n Q).symm.trans
    ((congrArg (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)) hQ).trans
      (reeIntermediateCurve_stalk_ramification_atlas n s t c hc))

end Ree.RationalEquationField
