/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.NormalizationBorelInertia

/-! Off the marked quotient image the Borel inertia is trivial. The
ramification tower therefore identifies the intermediate index with the
full geometric inertia order. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeNormalizationBorel_inertia_bot (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (RingHom.ker φ).inertia (BorelGroup n) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro b hb
  have hbG : matrixGroupBorel n b ∈ (RingHom.ker φ).inertia (ReeMatrixGroup n) := hb
  have hbgeo : matrixGroupBorel n b ∈ reeGeometricStabilizer n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) :=
    Eq.mpr (congrArg (fun H : Subgroup (ReeMatrixGroup n) => matrixGroupBorel n b ∈ H)
      (reeQuotientNormalization_geometric_inertia n φ)) hbG
  exact reeGeometricStabilizer_borel_conjugate_trivial n
    (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) hx 1 b
      (by simpa only [one_mul, inv_one, mul_one] using hbgeo)

theorem reeNormalizationBorel_ramification_one (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (RingHom.ker φ).ramificationIdx (reeIntermediateNormalization n) = 1 := by
  letI := RingHom.ker_isPrime φ
  have hc : Nat.card ((RingHom.ker φ).inertia (BorelGroup n)) = 1 :=
    (congrArg (fun H : Subgroup (BorelGroup n) => Nat.card H)
      (reeNormalizationBorel_inertia_bot n φ hx)).trans Subgroup.card_bot
  exact (reeNormalizationBorel_inertia_card n p Q (RingHom.ker φ)).symm.trans hc

theorem reeNormalizationTower_index_eq_intermediate (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (RingHom.ker φ).ramificationIdx (reeQuotientPolynomialRing n) =
      Q.ramificationIdx (reeQuotientPolynomialRing n) :=
  (reeNormalizationTower_ramification n (RingHom.ker φ) Q).trans
    ((congrArg (fun e : ℕ => Q.ramificationIdx (reeQuotientPolynomialRing n) * e)
      (reeNormalizationBorel_ramification_one n φ p Q hx)).trans (mul_one _))

theorem reeIntermediateNormalization_geometric_ramification (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (reeGeometricStabilizer n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) =
        Q.ramificationIdx (reeQuotientPolynomialRing n) := by
  letI : (RingHom.ker φ).LiesOver p := Ideal.LiesOver.trans (RingHom.ker φ) Q p
  exact (reeQuotientNormalization_geometric_ramification n φ p).trans
    (reeNormalizationTower_index_eq_intermediate n φ p Q hx)

theorem reeIntermediateNormalization_coset_orbits_ramification (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeInertiaCosetOrbits n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) *
        Q.ramificationIdx (reeQuotientPolynomialRing n) = q n ^ 3 + 1 :=
  (congrArg (fun m : ℕ => Nat.card (ReeInertiaCosetOrbits n
    (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) * m)
    (reeIntermediateNormalization_geometric_ramification n φ p Q hx)).symm.trans
      (reeGeometricStabilizer_coset_orbits_mul_card n
        (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) hx)

theorem reeIntermediateNormalization_ramification_coprime (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (Q.ramificationIdx (reeQuotientPolynomialRing n)).Coprime 3 := by
  letI : (RingHom.ker φ).LiesOver p := Ideal.LiesOver.trans (RingHom.ker φ) Q p
  rw [← reeNormalizationTower_index_eq_intermediate n φ p Q hx]
  exact reeQuotientNormalization_ramification_coprime n φ p hx

theorem reeIntermediateNormalization_ramification_dvd (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    [(RingHom.ker φ).LiesOver Q]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Q.ramificationIdx (reeQuotientPolynomialRing n) ∣ q n ^ 3 + 1 := by
  letI : (RingHom.ker φ).LiesOver p := Ideal.LiesOver.trans (RingHom.ker φ) Q p
  rw [← reeNormalizationTower_index_eq_intermediate n φ p Q hx]
  exact reeQuotientNormalization_ramification_dvd n φ p hx

end Ree.RationalEquationField
