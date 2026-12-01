/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientInverseGeometricInertia
public import Ree.InverseNormalizationBorelInertia
public import Ree.GrossTameInertiaDegree

/-! Off-marked inverse-target geometric inertia and native tower indices.
All scalar maps, charts and inertia subgroups are those of the original tower. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeQuotientInverseNormalization_ramification_coprime (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    ((RingHom.ker φ).ramificationIdx (reeQuotientInversePolynomialRing n)).Coprime 3 :=
  Eq.mp (congrArg (fun m : ℕ => m.Coprime 3)
    (reeQuotientInverseNormalization_geometric_ramification n φ p))
    (reeGeometricStabilizer_coprime_three n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) hx)

theorem reeQuotientInverseNormalization_ramification_dvd (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (RingHom.ker φ).ramificationIdx (reeQuotientInversePolynomialRing n) ∣ q n ^ 3 + 1 :=
  Eq.mp (congrArg (fun m : ℕ => m ∣ q n ^ 3 + 1)
    (reeQuotientInverseNormalization_geometric_ramification n φ p))
    (reeGeometricStabilizer_card_dvd n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) hx)

theorem reeInverseNormalizationBorel_inertia_bot (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (RingHom.ker φ).inertia (BorelGroup n) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro b hb
  have hbG : matrixGroupBorel n b ∈ (RingHom.ker φ).inertia (ReeMatrixGroup n) := hb
  have hbgeo : matrixGroupBorel n b ∈ reeGeometricStabilizer n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) :=
    Eq.mpr (congrArg (fun H : Subgroup (ReeMatrixGroup n) => matrixGroupBorel n b ∈ H)
      (reeQuotientInverseNormalization_geometric_inertia n φ)) hbG
  exact reeGeometricStabilizer_borel_conjugate_trivial n
    (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) hx 1 b
      (by simpa only [one_mul, inv_one, mul_one] using hbgeo)

theorem reeInverseNormalizationBorel_ramification_one (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (RingHom.ker φ).ramificationIdx (reeIntermediateInverseNormalization n) = 1 := by
  letI := RingHom.ker_isPrime φ
  have hc : Nat.card ((RingHom.ker φ).inertia (BorelGroup n)) = 1 :=
    (congrArg (fun H : Subgroup (BorelGroup n) => Nat.card H)
      (reeInverseNormalizationBorel_inertia_bot n φ hx)).trans Subgroup.card_bot
  exact (reeInverseNormalizationBorel_inertia_card n p Q (RingHom.ker φ)).symm.trans hc

theorem reeInverseNormalizationTower_index_eq_intermediate (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (RingHom.ker φ).ramificationIdx (reeQuotientInversePolynomialRing n) =
      Q.ramificationIdx (reeQuotientInversePolynomialRing n) :=
  (reeInverseNormalizationTower_ramification n (RingHom.ker φ) Q).trans
    ((congrArg (fun e : ℕ => Q.ramificationIdx (reeQuotientInversePolynomialRing n) * e)
      (reeInverseNormalizationBorel_ramification_one n φ p Q hx)).trans (mul_one _))

theorem reeIntermediateInverseNormalization_geometric_ramification (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (reeGeometricStabilizer n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)) =
        Q.ramificationIdx (reeQuotientInversePolynomialRing n) := by
  letI : (RingHom.ker φ).LiesOver p := Ideal.LiesOver.trans (RingHom.ker φ) Q p
  exact (reeQuotientInverseNormalization_geometric_ramification n φ p).trans
    (reeInverseNormalizationTower_index_eq_intermediate n φ p Q hx)

theorem reeIntermediateInverseNormalization_coset_orbits_ramification (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeInertiaCosetOrbits n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)) *
        Q.ramificationIdx (reeQuotientInversePolynomialRing n) = q n ^ 3 + 1 :=
  (congrArg (fun m : ℕ => Nat.card (ReeInertiaCosetOrbits n
    (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)) * m)
    (reeIntermediateInverseNormalization_geometric_ramification n φ p Q hx)).symm.trans
      (reeGeometricStabilizer_coset_orbits_mul_card n
        (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) hx)

theorem reeIntermediateInverseNormalization_ramification_coprime (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (Q.ramificationIdx (reeQuotientInversePolynomialRing n)).Coprime 3 := by
  letI : (RingHom.ker φ).LiesOver p := Ideal.LiesOver.trans (RingHom.ker φ) Q p
  rw [← reeInverseNormalizationTower_index_eq_intermediate n φ p Q hx]
  exact reeQuotientInverseNormalization_ramification_coprime n φ p hx

theorem reeIntermediateInverseNormalization_ramification_dvd (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Q.ramificationIdx (reeQuotientInversePolynomialRing n) ∣ q n ^ 3 + 1 := by
  letI : (RingHom.ker φ).LiesOver p := Ideal.LiesOver.trans (RingHom.ker φ) Q p
  rw [← reeInverseNormalizationTower_index_eq_intermediate n φ p Q hx]
  exact reeQuotientInverseNormalization_ramification_dvd n φ p hx

end Ree.RationalEquationField
