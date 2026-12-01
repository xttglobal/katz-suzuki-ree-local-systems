/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullActualBranchProfile

/-! Upper index one on the original normalization charts, with canonical
residue points and contracted maximal primes constructed. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem reeOrdinaryFull_offMarked_upper_index_one (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (hb : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (RingHom.ker φ).ramificationIdx (reeIntermediateNormalization n) = 1 := by
  let a := Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n
  let Q := PrimeSpectrum.comap (algebraMap (reeIntermediateNormalization n) (reeQuotientNormalization n))
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientNormalization n))
  have hm : reeIntermediateNormalizationChart n Q = gluedCoverMap n (a (IsLocalRing.closedPoint K)) :=
    Ladic.chart_fieldPoint_base_eq (gluedCoverMap n) (reeIntermediateNormalizationChart n)
      (reeQuotientNormalizationChart n) (reeNormalizationTowerChart_factor n).symm φ a rfl
  have hg : gluedCoverMap n (a (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n) := by
    intro he
    exact hb ((congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f (a (IsLocalRing.closedPoint K)))
      (reeIntermediateCurve_factor n)).symm.trans
        ((congrArg (reeIntermediateCurve n) he).trans (reeIntermediateCurve_genericPoint n)))
  have hQ := Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateNormalizationChart n) Q (hm.trans_ne hg)
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  let p := Q.asIdeal.under (reeQuotientPolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Q.asIdeal.LiesOver p := Ideal.over_under _
  letI : (RingHom.ker φ).LiesOver Q.asIdeal := Ideal.over_under _
  exact reeNormalizationBorel_ramification_one n φ p Q.asIdeal hx

theorem reeInverseFull_offMarked_upper_index_one (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (hb : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (RingHom.ker φ).ramificationIdx (reeIntermediateInverseNormalization n) = 1 := by
  let a := Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n
  let Q := PrimeSpectrum.comap (algebraMap (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n))
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientInverseNormalization n))
  have hm : reeIntermediateInverseNormalizationChart n Q = gluedCoverMap n (a (IsLocalRing.closedPoint K)) :=
    Ladic.chart_fieldPoint_base_eq (gluedCoverMap n) (reeIntermediateInverseNormalizationChart n)
      (reeQuotientInverseNormalizationChart n) (reeInverseNormalizationTowerChart_factor n).symm φ a rfl
  have hg : gluedCoverMap n (a (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n) := by
    intro he
    exact hb ((congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f (a (IsLocalRing.closedPoint K)))
      (reeIntermediateCurve_factor n)).symm.trans
        ((congrArg (reeIntermediateCurve n) he).trans (reeIntermediateCurve_genericPoint n)))
  have hQ := Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateInverseNormalizationChart n) Q (hm.trans_ne hg)
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  let p := Q.asIdeal.under (reeQuotientInversePolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Q.asIdeal.LiesOver p := Ideal.over_under _
  letI : (RingHom.ker φ).LiesOver Q.asIdeal := Ideal.over_under _
  exact reeInverseNormalizationBorel_ramification_one n φ p Q.asIdeal hx

end Ree.RationalEquationField
