/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GaloisNormalizationFiberDegree
public import Ree.FullMarkedActualFiberDifferent

/-! Full quotient closed-fiber degree and exact off-marked branch
cardinality, from original finite flat Galois normalization charts. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem ordinaryNativeActualFiberDegree (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n)) (hres : P.asIdeal.inertiaDeg (reeQuotientPolynomialRing n) = 1) :
    Nat.card (ReeFullQuotientFiber n (reeQuotientCurve n (reeQuotientNormalizationChart n P))) *
      P.asIdeal.ramificationIdx (reeQuotientPolynomialRing n) = Nat.card (ReeMatrixGroup n) := by
  letI : Module.Finite (reeQuotientPolynomialRing n) (reeQuotientNormalization n) := reeQuotientNormalization_finite n
  letI : Module.Free (reeQuotientPolynomialRing n) (reeQuotientNormalization n) := reeQuotientNormalization_free n
  letI : Module.Flat (reeQuotientPolynomialRing n) (reeQuotientNormalization n) := Module.Flat.of_free
  exact Ladic.normalizationChart_fiber_card_mul_index (G := ReeMatrixGroup n)
    (reeQuotientCurve n) (reeQuotientAffineBaseChart n) (reeQuotientNormalizationChart n)
    (reeQuotientNormalizationChart_over n)
    (Ladic.normalizationChart_mem_range (reeQuotientCurve n) (reeQuotientAffineBaseChart n)
      (reeQuotientNormalizationModelIso n)) P hres

private theorem inverseNativeActualFiberDegree (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n)) (hres : P.asIdeal.inertiaDeg (reeQuotientInversePolynomialRing n) = 1) :
    Nat.card (ReeFullQuotientFiber n (reeQuotientCurve n (reeQuotientInverseNormalizationChart n P))) *
      P.asIdeal.ramificationIdx (reeQuotientInversePolynomialRing n) = Nat.card (ReeMatrixGroup n) := by
  letI : Module.Finite (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) := reeQuotientInverseNormalization_finite n
  letI : Module.Free (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) := reeQuotientInverseNormalization_free n
  letI : Module.Flat (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) := Module.Flat.of_free
  exact Ladic.normalizationChart_fiber_card_mul_index (G := ReeMatrixGroup n)
    (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n) (reeQuotientInverseNormalizationChart n)
    (reeQuotientInverseNormalizationChart_over n)
    (Ladic.normalizationChart_mem_range (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n)
      (reeQuotientInverseNormalizationModelIso n)) P hres

theorem reeOrdinaryFull_actual_fiber_card_mul_index (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n))
    (hb : reeQuotientCurve n (reeQuotientNormalizationChart n P) ≠ genericPoint (gluedBaseScheme n)) :
    Nat.card (ReeFullQuotientFiber n (reeQuotientCurve n (reeQuotientNormalizationChart n P))) *
      Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) (reeQuotientNormalizationChart n P) = reeOrder n := by
  let p := PrimeSpectrum.comap (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n)) P
  have hp : reeQuotientAffineBaseChart n p = reeQuotientCurve n (reeQuotientNormalizationChart n P) :=
    (congrArg (fun f : Spec (.of (reeQuotientNormalization n)) ⟶ gluedBaseScheme n => f P)
      (reeQuotientNormalizationChart_over n)).symm
  have hpn := Ladic.openChart_nonGeneric_prime_ne_bot (reeQuotientAffineBaseChart n) p (hp.trans_ne hb)
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal hpn
  letI : P.asIdeal.LiesOver p.asIdeal := Ideal.over_under _
  have hd := ordinaryNativeActualFiberDegree n P
    (reeQuotientNormalization_residue_degree n p.asIdeal P.asIdeal)
  exact (congrArg (fun d : ℕ =>
    Nat.card (ReeFullQuotientFiber n (reeQuotientCurve n (reeQuotientNormalizationChart n P))) * d)
    (reeFullNormalization_stalk_ramification n P)).trans (hd.trans (matrixGroup_card n))

theorem reeInverseFull_actual_fiber_card_mul_index (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n))
    (hb : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) ≠ genericPoint (gluedBaseScheme n)) :
    Nat.card (ReeFullQuotientFiber n (reeQuotientCurve n (reeQuotientInverseNormalizationChart n P))) *
      Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) = reeOrder n := by
  let p := PrimeSpectrum.comap (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)) P
  have hp : reeQuotientInverseAffineBaseChart n p = reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) :=
    (congrArg (fun f : Spec (.of (reeQuotientInverseNormalization n)) ⟶ gluedBaseScheme n => f P)
      (reeQuotientInverseNormalizationChart_over n)).symm
  have hpn := Ladic.openChart_nonGeneric_prime_ne_bot (reeQuotientInverseAffineBaseChart n) p (hp.trans_ne hb)
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal hpn
  letI : P.asIdeal.LiesOver p.asIdeal := Ideal.over_under _
  have hd := inverseNativeActualFiberDegree n P
    (reeQuotientInverseNormalization_residue_degree n p.asIdeal P.asIdeal)
  exact (congrArg (fun d : ℕ =>
    Nat.card (ReeFullQuotientFiber n (reeQuotientCurve n (reeQuotientInverseNormalizationChart n P))) * d)
    (reeFullInverseNormalization_stalk_ramification n P)).trans (hd.trans (matrixGroup_card n))

theorem reeFullQuotient_actual_fiber_card_mul_index (n : ℕ) (x : gluedScheme n)
    (hb : reeQuotientCurve n x ≠ genericPoint (gluedBaseScheme n)) :
    Nat.card (ReeFullQuotientFiber n (reeQuotientCurve n x)) *
      Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) x = reeOrder n := by
  rcases reeQuotientNormalizationCharts_covered n x with ⟨P, rfl⟩ | ⟨P, rfl⟩
  · exact reeOrdinaryFull_actual_fiber_card_mul_index n P hb
  · exact reeInverseFull_actual_fiber_card_mul_index n P hb

theorem reeFullQuotient_offMarked_branch_fiber_card (n : ℕ) (b : gluedBaseScheme n)
    (hb : b ∈ reeFullDifferentialBranchLocus n)
    (hx : b ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeFullQuotientFiber n b) = borelOrder n * ((q n + 1) * a n) := by
  obtain ⟨x, hxb⟩ := (reeQuotientCurve n).surjective b
  have hi := reeFullQuotient_offMarked_full_branch_index n x (hxb ▸ hb) (hxb.trans_ne hx)
  have hd := reeFullQuotient_actual_fiber_card_mul_index n x
    (hxb.trans_ne (reeFullDifferentialBranchLocus_nonGeneric n b hb))
  rw [hxb, hi] at hd
  have he : (borelOrder n * ((q n + 1) * a n)) * e n = reeOrder n := by
    rw [mul_assoc, intermediateDegree_factor, reeOrder_eq]
  exact Nat.eq_of_mul_eq_mul_right (e_pos n) (hd.trans he.symm)

end Ree.RationalEquationField
