/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullActualGeometricInertiaOrder

/-! Intrinsic indices of the original full quotient and exact geometric
inertia orders agree, with contracted maximality constructed. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem reeFullNormalization_stalk_ramification (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve n)
      (reeQuotientNormalizationChart n P) = P.asIdeal.ramificationIdx (reeQuotientPolynomialRing n) := by
  have he := Ladic.schemeStalkRamificationIndex_chart (reeQuotientCurve n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n))))
    (reeQuotientNormalizationChart n) (reeQuotientAffineBaseChart n)
    (reeQuotientNormalizationChart_over n) P
  exact he.trans (Ladic.schemeStalkRamificationIndex_Spec
    (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n))) P)

theorem reeFullInverseNormalization_stalk_ramification (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n)) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve n)
      (reeQuotientInverseNormalizationChart n P) = P.asIdeal.ramificationIdx (reeQuotientInversePolynomialRing n) := by
  have he := Ladic.schemeStalkRamificationIndex_chart (reeQuotientCurve n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))))
    (reeQuotientInverseNormalizationChart n) (reeQuotientInverseAffineBaseChart n)
    (reeQuotientInverseNormalizationChart_over n) P
  exact he.trans (Ladic.schemeStalkRamificationIndex_Spec
    (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))) P)

theorem reeOrdinaryFullGeometricInertia_full_stalk_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (hb : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n)) :
    Nat.card (reeGeometricStabilizer n (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) =
      Ladic.schemeStalkRamificationIndex (reeQuotientCurve n)
        ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) (IsLocalRing.closedPoint K)) := by
  let P : PrimeSpectrum (reeQuotientNormalization n) := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  let p : PrimeSpectrum (reeQuotientPolynomialRing n) :=
    PrimeSpectrum.comap (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n)) P
  have hp := Ladic.chart_fieldPoint_base_eq (reeQuotientCurve n) (reeQuotientAffineBaseChart n)
    (reeQuotientNormalizationChart n) (reeQuotientNormalizationChart_over n) φ _ rfl
  have hpn := Ladic.openChart_nonGeneric_prime_ne_bot (reeQuotientAffineBaseChart n) p (hp.trans_ne hb)
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal hpn
  letI : (RingHom.ker φ).LiesOver p.asIdeal := Ideal.over_under _
  have he := reeQuotientNormalization_geometric_ramification n φ p.asIdeal
  have hpoint : reeQuotientNormalizationChart n P =
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) (IsLocalRing.closedPoint K) :=
    congrArg (reeQuotientNormalizationChart n) (Ladic.spec_fieldPoint_eq_ker φ).symm
  exact he.trans ((reeFullNormalization_stalk_ramification n P).symm.trans
    (congrArg (Ladic.schemeStalkRamificationIndex (reeQuotientCurve n)) hpoint))

theorem reeInverseFullGeometricInertia_full_stalk_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (hb : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n)) :
    Nat.card (reeGeometricStabilizer n (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)) =
      Ladic.schemeStalkRamificationIndex (reeQuotientCurve n)
        ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) (IsLocalRing.closedPoint K)) := by
  let P : PrimeSpectrum (reeQuotientInverseNormalization n) := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  let p : PrimeSpectrum (reeQuotientInversePolynomialRing n) :=
    PrimeSpectrum.comap (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)) P
  have hp := Ladic.chart_fieldPoint_base_eq (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n)
    (reeQuotientInverseNormalizationChart n) (reeQuotientInverseNormalizationChart_over n) φ _ rfl
  have hpn := Ladic.openChart_nonGeneric_prime_ne_bot (reeQuotientInverseAffineBaseChart n) p (hp.trans_ne hb)
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal hpn
  letI : (RingHom.ker φ).LiesOver p.asIdeal := Ideal.over_under _
  have he := reeQuotientInverseNormalization_geometric_ramification n φ p.asIdeal
  have hpoint : reeQuotientInverseNormalizationChart n P =
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) (IsLocalRing.closedPoint K) :=
    congrArg (reeQuotientInverseNormalizationChart n) (Ladic.spec_fieldPoint_eq_ker φ).symm
  exact he.trans ((reeFullInverseNormalization_stalk_ramification n P).symm.trans
    (congrArg (Ladic.schemeStalkRamificationIndex (reeQuotientCurve n)) hpoint))

theorem reeFullGeometricInertia_full_stalk_index (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n)) :
    Nat.card (reeGeometricStabilizer n p) =
      Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) (p (IsLocalRing.closedPoint K)) := by
  rcases reeQuotientNormalization_fieldPoint_factors n p with ⟨φ, rfl⟩ | ⟨φ, rfl⟩
  · exact reeOrdinaryFullGeometricInertia_full_stalk_index n φ hb
  · exact reeInverseFullGeometricInertia_full_stalk_index n φ hb

theorem reeFullQuotient_offMarked_stalk_index_eq_intermediate (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) (p (IsLocalRing.closedPoint K)) =
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (gluedCoverMap n (p (IsLocalRing.closedPoint K))) :=
  (reeFullGeometricInertia_full_stalk_index n p hb).symm.trans
    (reeFullGeometricInertia_stalk_index n p hb hx)

theorem reeFullQuotient_offMarked_branch_stalk_index (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ∈ reeIntermediateDifferentialBranchLocus n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) (p (IsLocalRing.closedPoint K)) = e n :=
  (reeFullGeometricInertia_full_stalk_index n p (reeIntermediateDifferentialBranchLocus_nonGeneric n _ hb)).symm.trans
    (reeFullGeometricInertia_offMarked_branch_order n p hb hx)

theorem reeFullQuotient_zero_offMarked_stalk_index_one {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme 0)
    (hb : reeQuotientCurve 0 (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme 0))
    (hx : reeQuotientCurve 0 (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve 0 (markedPoint 0)) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve 0) (p (IsLocalRing.closedPoint K)) = 1 :=
  (reeFullGeometricInertia_full_stalk_index 0 p hb).symm.trans
    (reeFullGeometricInertia_zero_offMarked_order_one p hb hx)

end Ree.RationalEquationField
