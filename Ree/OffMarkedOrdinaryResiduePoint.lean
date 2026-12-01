/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedOrdinaryResidueChart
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

theorem reeOrdinaryOffMarked_ramification_coprime (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateNormalization n)) (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n)) :
    (Q.asIdeal.ramificationIdx (reeQuotientPolynomialRing n)).Coprime 3 := by
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  letI : (RingHom.ker (reeOrdinaryResidueLiftMap n Q)).LiesOver Q.asIdeal := reeOrdinaryResidueLift_kernel_liesOver n Q
  let p := Q.asIdeal.under (reeQuotientPolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Q.asIdeal.LiesOver p := Ideal.over_under _
  exact reeIntermediateNormalization_ramification_coprime n (reeOrdinaryResidueLiftMap n Q) p Q.asIdeal
    ((reeOrdinaryResidueLift_quotient_point n Q).trans_ne hx)

theorem reeOrdinaryOffMarked_ramification_dvd (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateNormalization n)) (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n)) :
    Q.asIdeal.ramificationIdx (reeQuotientPolynomialRing n) ∣ q n ^ 3 + 1 := by
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  letI : (RingHom.ker (reeOrdinaryResidueLiftMap n Q)).LiesOver Q.asIdeal := reeOrdinaryResidueLift_kernel_liesOver n Q
  let p := Q.asIdeal.under (reeQuotientPolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Q.asIdeal.LiesOver p := Ideal.over_under _
  exact reeIntermediateNormalization_ramification_dvd n (reeOrdinaryResidueLiftMap n Q) p Q.asIdeal
    ((reeOrdinaryResidueLift_quotient_point n Q).trans_ne hx)

end Ree.RationalEquationField
