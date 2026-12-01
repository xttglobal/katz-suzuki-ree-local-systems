/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedOrdinaryResiduePoint
public import Ree.OffMarkedInverseResiduePoint
public import Ree.IntermediateNormalizationStalkRamification
public import Ree.IntermediateInverseNormalizationStalkRamification
public import Ree.IntermediateActualBranchProfile
public import Ladic.NormalizationGlobalFiber

/-! The original full geometric inertia order is the original intermediate
intrinsic index off the marked image. All primes and maximality witnesses
are constructed from the full field-valued point. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem reeOrdinaryFullGeometricInertia_stalk_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (hb : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (reeGeometricStabilizer n (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) =
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
        (gluedCoverMap n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
          (IsLocalRing.closedPoint K))) := by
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
  exact (reeIntermediateNormalization_geometric_ramification n φ p Q.asIdeal hx).trans
    ((reeIntermediateNormalization_stalk_ramification n Q).symm.trans
      (congrArg (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)) hm))

theorem reeInverseFullGeometricInertia_stalk_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (hb : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (reeGeometricStabilizer n (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)) =
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
        (gluedCoverMap n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
          (IsLocalRing.closedPoint K))) := by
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
  exact (reeIntermediateInverseNormalization_geometric_ramification n φ p Q.asIdeal hx).trans
    ((reeIntermediateInverseNormalization_stalk_ramification n Q).symm.trans
      (congrArg (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)) hm))

end Ree.RationalEquationField
