/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateNormalizationDifferentKaehler
public import Ree.IntermediateNormalizationChart
public import Ree.IntermediateInverseNormalizationChart
public import Ladic.MonogenicSchemeStalkAnnihilator

/-! The trace-dual differents, transported through the normalization charts,
equal intrinsic annihilator ideals of the original scheme differential stalk.
This identifies ideals, not merely their lengths. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem reeIntermediateNormalization_stalk_different_comap (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateNormalization n)) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) (reeIntermediateNormalizationChart n) Q =
      Ladic.schemeStalkKaehlerAnnihilator (reeIntermediateCurve n) (reeIntermediateNormalizationChart n Q) := by
  exact Ladic.monogenicSchemeChartStalkIdeal (K := reeInvariantInBase n) (L := Base n)
    (reeIntermediateCurve n) (reeIntermediateNormalizationChart n) (reeQuotientAffineBaseChart n)
    (reeIntermediateNormalizationChart_over n) (reeIntermediateNormalization_monogenic n) Q

theorem reeIntermediateInverseNormalization_stalk_different_comap (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) (reeIntermediateInverseNormalizationChart n) Q =
      Ladic.schemeStalkKaehlerAnnihilator (reeIntermediateCurve n) (reeIntermediateInverseNormalizationChart n Q) := by
  exact Ladic.monogenicSchemeChartStalkIdeal (K := reeInvariantInBase n) (L := Base n)
    (reeIntermediateCurve n) (reeIntermediateInverseNormalizationChart n) (reeQuotientInverseAffineBaseChart n)
    (reeIntermediateInverseNormalizationChart_over n) (reeIntermediateInverseNormalization_monogenic n) Q

end Ree.RationalEquationField
