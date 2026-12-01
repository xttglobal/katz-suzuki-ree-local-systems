/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientGeometricInertia
public import Ree.GrossTameInertiaDegree

/-! Transfer the proved geometric inertia restrictions to Mathlib's
ramification index of the full quotient normalization. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise

theorem reeQuotientNormalization_geometric_stabilizer (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p] :
    reeGeometricStabilizer n (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) =
      MulAction.stabilizer (ReeMatrixGroup n) (RingHom.ker φ) := by
  letI := RingHom.ker_isPrime φ
  exact (reeQuotientNormalization_geometric_inertia n φ).trans
    (reeQuotientNormalization_inertia_eq_stabilizer n p (RingHom.ker φ))

theorem reeQuotientNormalization_ramification_coprime (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    ((RingHom.ker φ).ramificationIdx (reeQuotientPolynomialRing n)).Coprime 3 :=
  Eq.mp (congrArg (fun m : ℕ => m.Coprime 3)
    (reeQuotientNormalization_geometric_ramification n φ p))
    (reeGeometricStabilizer_coprime_three n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) hx)

theorem reeQuotientNormalization_ramification_dvd (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    (RingHom.ker φ).ramificationIdx (reeQuotientPolynomialRing n) ∣ q n ^ 3 + 1 :=
  Eq.mp (congrArg (fun m : ℕ => m ∣ q n ^ 3 + 1)
    (reeQuotientNormalization_geometric_ramification n φ p))
    (reeGeometricStabilizer_card_dvd n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) hx)

theorem reeQuotientNormalization_coset_orbits_ramification (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeInertiaCosetOrbits n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) *
        (RingHom.ker φ).ramificationIdx (reeQuotientPolynomialRing n) = q n ^ 3 + 1 :=
  (congrArg (fun m : ℕ => Nat.card (ReeInertiaCosetOrbits n
    (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) * m)
    (reeQuotientNormalization_geometric_ramification n φ p)).symm.trans
      (reeGeometricStabilizer_coset_orbits_mul_card n
        (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) hx)

end Ree.RationalEquationField
