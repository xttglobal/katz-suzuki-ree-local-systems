/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedInverseResidueChart
public import Ree.NormalizationTowerChart
public import Ree.InverseNormalizationTowerChart
public import Ree.IntermediateGeometricRamification
public import Ree.OffMarkedInverseGeometricRamification

/-! Residue-field lifts of intermediate normalization points. The auxiliary
full prime, field-valued point and contracted maximal base prime are
constructed from the given intermediate point. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem reeInverseOffMarked_ramification_coprime (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateInverseNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n)) :
    (Q.asIdeal.ramificationIdx (reeQuotientInversePolynomialRing n)).Coprime 3 := by
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  letI : (RingHom.ker (reeInverseResidueLiftMap n Q)).LiesOver Q.asIdeal := reeInverseResidueLift_kernel_liesOver n Q
  let p := Q.asIdeal.under (reeQuotientInversePolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Q.asIdeal.LiesOver p := Ideal.over_under _
  exact reeIntermediateInverseNormalization_ramification_coprime n (reeInverseResidueLiftMap n Q) p Q.asIdeal
    ((reeInverseResidueLift_quotient_point n Q).trans_ne hx)

theorem reeInverseOffMarked_ramification_dvd (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateInverseNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n)) :
    Q.asIdeal.ramificationIdx (reeQuotientInversePolynomialRing n) ∣ q n ^ 3 + 1 := by
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  letI : (RingHom.ker (reeInverseResidueLiftMap n Q)).LiesOver Q.asIdeal := reeInverseResidueLift_kernel_liesOver n Q
  let p := Q.asIdeal.under (reeQuotientInversePolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Q.asIdeal.LiesOver p := Ideal.over_under _
  exact reeIntermediateInverseNormalization_ramification_dvd n (reeInverseResidueLiftMap n Q) p Q.asIdeal
    ((reeInverseResidueLift_quotient_point n Q).trans_ne hx)

end Ree.RationalEquationField
