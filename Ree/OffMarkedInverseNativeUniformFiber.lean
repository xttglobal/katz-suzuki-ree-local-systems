/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedInverseResiduePoint
public import Ree.IntermediateInverseStalkOrbitIndex
public import Ree.IntermediateInverseNormalizationClosedFiber
public import Ree.OffMarkedGeometricOrbitLength

/-! Uniform indices and degree identity for off-marked prime fibers. The full
residue-field point and maximal base prime are constructed. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical BigOperators
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem reeInverseOffMarked_native_fiber_uniform_index (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n))
    (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateInverseNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n))
    (R : (Q.asIdeal.under (reeQuotientInversePolynomialRing n)).primesOver (reeIntermediateInverseNormalization n)) :
    R.val.ramificationIdx (reeQuotientInversePolynomialRing n) = Q.asIdeal.ramificationIdx (reeQuotientInversePolynomialRing n) := by
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  letI : (RingHom.ker (reeInverseResidueLiftMap n Q)).LiesOver Q.asIdeal := reeInverseResidueLift_kernel_liesOver n Q
  let p := Q.asIdeal.under (reeQuotientInversePolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Q.asIdeal.LiesOver p := Ideal.over_under _
  letI : (RingHom.ker (reeInverseResidueLiftMap n Q)).LiesOver p :=
    Ideal.LiesOver.trans (RingHom.ker (reeInverseResidueLiftMap n Q)) Q.asIdeal p
  have hfull := (reeInverseResidueLift_quotient_point n Q).trans_ne hx
  exact (reeIntermediateInverseFiber_geometric_prime_index n (reeInverseResidueLiftMap n Q) p R).trans
    ((reeOffMarkedGeometric_quotient_orbit_length n
      (Spec.map (CommRingCat.ofHom (reeInverseResidueLiftMap n Q)) ≫ reeQuotientInverseNormalizationChart n)
      hfull _).trans (reeIntermediateInverseNormalization_geometric_ramification n (reeInverseResidueLiftMap n Q) p Q.asIdeal hfull))

theorem reeInverseOffMarked_native_fiber_card_mul_index (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n))
    (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateInverseNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card ((Q.asIdeal.under (reeQuotientInversePolynomialRing n)).primesOver (reeIntermediateInverseNormalization n)) *
      Q.asIdeal.ramificationIdx (reeQuotientInversePolynomialRing n) = q n ^ 3 + 1 := by
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  let p := Q.asIdeal.under (reeQuotientInversePolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Fintype (p.primesOver (reeIntermediateInverseNormalization n)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hu : ∀ R : p.primesOver (reeIntermediateInverseNormalization n), R.val.ramificationIdx (reeQuotientInversePolynomialRing n) =
      Q.asIdeal.ramificationIdx (reeQuotientInversePolynomialRing n) := reeInverseOffMarked_native_fiber_uniform_index n Q hQ hx
  have hs := reeIntermediateInverseNormalization_fiber_ramification_sum n p
  simp only [hu, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  exact (congrArg (fun m : ℕ => m * Q.asIdeal.ramificationIdx (reeQuotientInversePolynomialRing n))
    (Nat.card_eq_fintype_card)).trans hs

end Ree.RationalEquationField
