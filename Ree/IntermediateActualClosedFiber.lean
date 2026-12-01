/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NormalizationFiberThroughPoint
public import Ree.IntermediateNormalizationStalkRamification
public import Ree.IntermediateInverseNormalizationStalkRamification
public import Ree.NormalizationBothChartsCover

/-! Entire fibers of the original intermediate scheme map and their
ordinary/inverse prime equivalences. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

def ReeIntermediateClosedFiber (n : ℕ) (b : gluedBaseScheme n) :=
  {z : gluedBaseScheme n // reeIntermediateCurve n z = b}

def reeOrdinaryActualClosedFiberEquiv (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n)) :
    (Q.asIdeal.under (reeQuotientPolynomialRing n)).primesOver (reeIntermediateNormalization n) ≃
      ReeIntermediateClosedFiber n (reeIntermediateCurve n (reeIntermediateNormalizationChart n Q)) :=
  Ladic.normalizationFiberThroughPointEquiv (reeIntermediateCurve n) (reeQuotientAffineBaseChart n)
    (reeIntermediateNormalizationChart n) (reeIntermediateNormalizationChart_over n)
    (Ladic.normalizationChart_mem_range (reeIntermediateCurve n) (reeQuotientAffineBaseChart n)
      (reeIntermediateNormalizationModelIso n)) Q

theorem reeOrdinaryActualClosedFiberEquiv_apply (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n))
    (R : (Q.asIdeal.under (reeQuotientPolynomialRing n)).primesOver (reeIntermediateNormalization n)) :
    (reeOrdinaryActualClosedFiberEquiv n Q R).val = reeIntermediateNormalizationChart n ⟨R.val, R.property.1⟩ := rfl

theorem reeOrdinaryActualClosedFiberEquiv_index (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n))
    (R : (Q.asIdeal.under (reeQuotientPolynomialRing n)).primesOver (reeIntermediateNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (reeOrdinaryActualClosedFiberEquiv n Q R).val =
      R.val.ramificationIdx (reeQuotientPolynomialRing n) :=
  (congrArg (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n))
    (reeOrdinaryActualClosedFiberEquiv_apply n Q R)).trans
      (reeIntermediateNormalization_stalk_ramification n ⟨R.val, R.property.1⟩)

def reeInverseActualClosedFiberEquiv (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) :
    (Q.asIdeal.under (reeQuotientInversePolynomialRing n)).primesOver (reeIntermediateInverseNormalization n) ≃
      ReeIntermediateClosedFiber n (reeIntermediateCurve n (reeIntermediateInverseNormalizationChart n Q)) :=
  Ladic.normalizationFiberThroughPointEquiv (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n)
    (reeIntermediateInverseNormalizationChart n) (reeIntermediateInverseNormalizationChart_over n)
    (Ladic.normalizationChart_mem_range (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n)
      (reeIntermediateInverseNormalizationModelIso n)) Q

theorem reeInverseActualClosedFiberEquiv_apply (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n))
    (R : (Q.asIdeal.under (reeQuotientInversePolynomialRing n)).primesOver (reeIntermediateInverseNormalization n)) :
    (reeInverseActualClosedFiberEquiv n Q R).val = reeIntermediateInverseNormalizationChart n ⟨R.val, R.property.1⟩ := rfl

theorem reeInverseActualClosedFiberEquiv_index (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n))
    (R : (Q.asIdeal.under (reeQuotientInversePolynomialRing n)).primesOver (reeIntermediateInverseNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (reeInverseActualClosedFiberEquiv n Q R).val =
      R.val.ramificationIdx (reeQuotientInversePolynomialRing n) :=
  (congrArg (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n))
    (reeInverseActualClosedFiberEquiv_apply n Q R)).trans
      (reeIntermediateInverseNormalization_stalk_ramification n ⟨R.val, R.property.1⟩)

end Ree.RationalEquationField
