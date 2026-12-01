/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseNormalizationChart
public import Ree.IntermediateAtlasStalkRamification
public import Ladic.SchemeStalkRamification

/-! The normalization prime index is the intrinsic index of the
constructed intermediate curve at its chart point. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeIntermediateInverseNormalization_stalk_ramification (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeIntermediateInverseNormalizationChart n Q) =
        Q.asIdeal.ramificationIdx (reeQuotientInversePolynomialRing n) := by
  have he := Ladic.schemeStalkRamificationIndex_chart (reeIntermediateCurve n)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n))))
    (reeIntermediateInverseNormalizationChart n) (reeQuotientInverseAffineBaseChart n)
    (reeIntermediateInverseNormalizationChart_over n) Q
  exact he.trans (Ladic.schemeStalkRamificationIndex_Spec
    (CommRingCat.ofHom
      (algebraMap (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n))) Q)

theorem reeIntermediateInverseNormalization_atlas_ramification (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) (s t : Bool)
    (c : LaurentTower.Constants n)
    (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0)
    (hQ : reeIntermediateInverseNormalizationChart n Q =
      baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) :
    Q.asIdeal.ramificationIdx (reeQuotientInversePolynomialRing n) =
      reeIntermediateAtlasRamificationIndex n s t c hc :=
  (reeIntermediateInverseNormalization_stalk_ramification n Q).symm.trans
    ((congrArg (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)) hQ).trans
      (reeIntermediateCurve_stalk_ramification_atlas n s t c hc))

end Ree.RationalEquationField
