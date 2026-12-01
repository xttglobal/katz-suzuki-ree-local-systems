/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedOrdinaryResiduePoint
public import Ree.IntermediateStalkOrbitIndex
public import Ree.IntermediateNormalizationClosedFiber
public import Ree.OffMarkedGeometricOrbitLength

/-! Uniform indices and degree identity for off-marked prime fibers. The full
residue-field point and maximal base prime are constructed. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical BigOperators
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem reeOrdinaryOffMarked_native_fiber_uniform_index (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n))
    (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n))
    (R : (Q.asIdeal.under (reeQuotientPolynomialRing n)).primesOver (reeIntermediateNormalization n)) :
    R.val.ramificationIdx (reeQuotientPolynomialRing n) = Q.asIdeal.ramificationIdx (reeQuotientPolynomialRing n) := by
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  letI : (RingHom.ker (reeOrdinaryResidueLiftMap n Q)).LiesOver Q.asIdeal := reeOrdinaryResidueLift_kernel_liesOver n Q
  let p := Q.asIdeal.under (reeQuotientPolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Q.asIdeal.LiesOver p := Ideal.over_under _
  letI : (RingHom.ker (reeOrdinaryResidueLiftMap n Q)).LiesOver p :=
    Ideal.LiesOver.trans (RingHom.ker (reeOrdinaryResidueLiftMap n Q)) Q.asIdeal p
  have hfull := (reeOrdinaryResidueLift_quotient_point n Q).trans_ne hx
  exact (reeIntermediateNormalization_closed_fiber_uniform_index n (reeOrdinaryResidueLiftMap n Q) p hfull R).trans
    (reeIntermediateNormalization_geometric_ramification n (reeOrdinaryResidueLiftMap n Q) p Q.asIdeal hfull)

theorem reeOrdinaryOffMarked_native_fiber_card_mul_index (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n))
    (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card ((Q.asIdeal.under (reeQuotientPolynomialRing n)).primesOver (reeIntermediateNormalization n)) *
      Q.asIdeal.ramificationIdx (reeQuotientPolynomialRing n) = q n ^ 3 + 1 := by
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  let p := Q.asIdeal.under (reeQuotientPolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Fintype (p.primesOver (reeIntermediateNormalization n)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hu : ∀ R : p.primesOver (reeIntermediateNormalization n), R.val.ramificationIdx (reeQuotientPolynomialRing n) =
      Q.asIdeal.ramificationIdx (reeQuotientPolynomialRing n) := reeOrdinaryOffMarked_native_fiber_uniform_index n Q hQ hx
  have hs := reeIntermediateNormalization_fiber_ramification_sum n p
  simp only [hu, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  exact (congrArg (fun m : ℕ => m * Q.asIdeal.ramificationIdx (reeQuotientPolynomialRing n))
    (Nat.card_eq_fintype_card)).trans hs

end Ree.RationalEquationField
