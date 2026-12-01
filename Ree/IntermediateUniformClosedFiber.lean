/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateGeometricFiber

/-! Every intermediate prime over an off-marked closed quotient point
has the same index. The number of those primes is exactly the number of
geometric inertia orbits, hence (q³+1)/|I|. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise

theorem reeIntermediateNormalization_conjugate_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n))
    (g : ReeMatrixGroup n) :
    ((g⁻¹ • RingHom.ker φ).under (reeIntermediateNormalization n)).ramificationIdx
        (reeQuotientPolynomialRing n) =
      Nat.card (reeGeometricStabilizer n
        (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) := by
  letI := RingHom.ker_isPrime φ
  let R : Ideal (reeQuotientNormalization n) := g⁻¹ • RingHom.ker φ
  let Q : Ideal (reeIntermediateNormalization n) := R.under (reeIntermediateNormalization n)
  letI : R.IsPrime := Ideal.IsPrime.smul (g⁻¹)
  letI : R.LiesOver p := Ideal.LiesOver.smul (g := g⁻¹)
  letI : R.LiesOver Q := Ideal.over_under (A := reeIntermediateNormalization n) R
  letI : Q.IsPrime := Ideal.IsPrime.under (reeIntermediateNormalization n) R
  letI : Q.LiesOver p := Ideal.LiesOver.tower_bot R Q p
  have hc : Nat.card (R.inertia (BorelGroup n)) = 1 :=
    (congrArg (fun H : Subgroup (BorelGroup n) => Nat.card H)
      (reeNormalizationBorel_conjugate_inertia_bot n φ p hx g)).trans Subgroup.card_bot
  have hu : R.ramificationIdx (reeIntermediateNormalization n) = 1 :=
    (reeNormalizationBorel_inertia_card n p Q R).symm.trans hc
  have ht := reeNormalizationTower_ramification n R Q
  have hm : Q.ramificationIdx (reeQuotientPolynomialRing n) *
      R.ramificationIdx (reeIntermediateNormalization n) =
        Q.ramificationIdx (reeQuotientPolynomialRing n) :=
    (congrArg (fun m : ℕ => Q.ramificationIdx (reeQuotientPolynomialRing n) * m) hu).trans
      (Nat.mul_one _)
  exact (ht.trans hm).symm.trans ((Ideal.ramificationIdx_smul (reeQuotientPolynomialRing n)
    (q := RingHom.ker φ) g⁻¹).trans (reeQuotientNormalization_geometric_ramification n φ p).symm)

theorem reeIntermediateNormalization_closed_fiber_uniform_index (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n))
    (Q : p.primesOver (reeIntermediateNormalization n)) :
    Q.1.ramificationIdx (reeQuotientPolynomialRing n) =
      Nat.card (reeGeometricStabilizer n
        (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) := by
  letI := RingHom.ker_isPrime φ
  let P := Ideal.primesOver.mk p (RingHom.ker φ)
  exact (Function.Surjective.forall
    (reeIntermediateFiberRepresentative_surjective n p P)
    (p := fun J : p.primesOver (reeIntermediateNormalization n) =>
      J.1.ramificationIdx (reeQuotientPolynomialRing n) =
        Nat.card (reeGeometricStabilizer n
          (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)))).mpr
      (fun g => reeIntermediateNormalization_conjugate_index n φ p hx g) Q

theorem reeIntermediateNormalization_offmarked_fiber_card (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p]
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (p.primesOver (reeIntermediateNormalization n)) =
      (q n ^ 3 + 1) / Nat.card (reeGeometricStabilizer n
        (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)) :=
  (reeIntermediateFiberGeometric_card n φ p).trans
    (reeGeometricStabilizer_coset_orbit_count n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) hx)

end Ree.RationalEquationField
