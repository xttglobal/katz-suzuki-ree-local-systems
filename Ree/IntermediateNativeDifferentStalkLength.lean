/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateNormalizationDifferentKaehler
public import Ree.IntermediateNormalizationChart
public import Ree.IntermediateInverseNormalizationChart
public import Ladic.MonogenicSchemeDifferentLength

/-! On both normalization charts, the differential length of the
original intermediate scheme cover equals the quotient length of the
localized trace-dual different. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem reeIntermediateNormalization_stalk_different_length (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateNormalization n)) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (reeIntermediateNormalizationChart n Q) =
        Ladic.localizedDifferentLength (reeQuotientPolynomialRing n)
          (reeIntermediateNormalization n) Q.asIdeal := by
  have he := Ladic.schemeStalkDifferentialLength_chart (reeIntermediateCurve n)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (reeQuotientPolynomialRing n) (reeIntermediateNormalization n))))
    (reeIntermediateNormalizationChart n) (reeQuotientAffineBaseChart n)
    (reeIntermediateNormalizationChart_over n) Q
  exact he.trans (Ladic.monogenicSchemeStalkDifferentLength
    (K := reeInvariantInBase n) (L := Base n) (reeIntermediateNormalization_monogenic n) Q)

theorem reeIntermediateInverseNormalization_stalk_different_length (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (reeIntermediateInverseNormalizationChart n Q) =
        Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n)
          (reeIntermediateInverseNormalization n) Q.asIdeal := by
  have he := Ladic.schemeStalkDifferentialLength_chart (reeIntermediateCurve n)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n))))
    (reeIntermediateInverseNormalizationChart n) (reeQuotientInverseAffineBaseChart n)
    (reeIntermediateInverseNormalizationChart_over n) Q
  exact he.trans (Ladic.monogenicSchemeStalkDifferentLength
    (K := reeInvariantInBase n) (L := Base n) (reeIntermediateInverseNormalization_monogenic n) Q)

end Ree.RationalEquationField
