/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateActualClosedFiber
public import Ree.OffMarkedOrdinaryNativeUniformFiber
public import Ree.OffMarkedInverseNativeUniformFiber

/-! Uniform original stalk indices and exact cardinality-times-index on
the entire scheme fiber through either normalization chart. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem reeOrdinaryActualClosedFiber_finite (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n)) (hQ : Q.asIdeal ≠ ⊥) :
    Finite (ReeIntermediateClosedFiber n (reeIntermediateCurve n (reeIntermediateNormalizationChart n Q))) := by
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  let p := Q.asIdeal.under (reeQuotientPolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Finite (p.primesOver (reeIntermediateNormalization n)) := Algebra.QuasiFinite.finite_primesOver p
  exact Finite.of_surjective (reeOrdinaryActualClosedFiberEquiv n Q) (reeOrdinaryActualClosedFiberEquiv n Q).surjective

theorem reeOrdinaryActualClosedFiber_uniform_index (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n)) (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n))
    (z : ReeIntermediateClosedFiber n (reeIntermediateCurve n (reeIntermediateNormalizationChart n Q))) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) z.val =
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (reeIntermediateNormalizationChart n Q) := by
  let R := (reeOrdinaryActualClosedFiberEquiv n Q).symm z
  have hz := congrArg (fun x => Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) x.val)
    ((reeOrdinaryActualClosedFiberEquiv n Q).apply_symm_apply z)
  exact hz.symm.trans ((reeOrdinaryActualClosedFiberEquiv_index n Q R).trans
    ((reeOrdinaryOffMarked_native_fiber_uniform_index n Q hQ hx R).trans
      (reeIntermediateNormalization_stalk_ramification n Q).symm))

theorem reeOrdinaryActualClosedFiber_card_mul_index (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n)) (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeIntermediateClosedFiber n (reeIntermediateCurve n (reeIntermediateNormalizationChart n Q))) *
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (reeIntermediateNormalizationChart n Q) = q n ^ 3 + 1 :=
  (congrArg₂ (fun a b : ℕ => a * b) (Nat.card_congr (reeOrdinaryActualClosedFiberEquiv n Q)).symm
    (reeIntermediateNormalization_stalk_ramification n Q)).trans
      (reeOrdinaryOffMarked_native_fiber_card_mul_index n Q hQ hx)

theorem reeInverseActualClosedFiber_finite (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) (hQ : Q.asIdeal ≠ ⊥) :
    Finite (ReeIntermediateClosedFiber n (reeIntermediateCurve n (reeIntermediateInverseNormalizationChart n Q))) := by
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  let p := Q.asIdeal.under (reeQuotientInversePolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Finite (p.primesOver (reeIntermediateInverseNormalization n)) := Algebra.QuasiFinite.finite_primesOver p
  exact Finite.of_surjective (reeInverseActualClosedFiberEquiv n Q) (reeInverseActualClosedFiberEquiv n Q).surjective

theorem reeInverseActualClosedFiber_uniform_index (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateInverseNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n))
    (z : ReeIntermediateClosedFiber n (reeIntermediateCurve n (reeIntermediateInverseNormalizationChart n Q))) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) z.val =
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (reeIntermediateInverseNormalizationChart n Q) := by
  let R := (reeInverseActualClosedFiberEquiv n Q).symm z
  have hz := congrArg (fun x => Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) x.val)
    ((reeInverseActualClosedFiberEquiv n Q).apply_symm_apply z)
  exact hz.symm.trans ((reeInverseActualClosedFiberEquiv_index n Q R).trans
    ((reeInverseOffMarked_native_fiber_uniform_index n Q hQ hx R).trans
      (reeIntermediateInverseNormalization_stalk_ramification n Q).symm))

theorem reeInverseActualClosedFiber_card_mul_index (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) (hQ : Q.asIdeal ≠ ⊥)
    (hx : reeIntermediateCurve n (reeIntermediateInverseNormalizationChart n Q) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeIntermediateClosedFiber n (reeIntermediateCurve n (reeIntermediateInverseNormalizationChart n Q))) *
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (reeIntermediateInverseNormalizationChart n Q) = q n ^ 3 + 1 :=
  (congrArg₂ (fun a b : ℕ => a * b) (Nat.card_congr (reeInverseActualClosedFiberEquiv n Q)).symm
    (reeIntermediateInverseNormalization_stalk_ramification n Q)).trans
      (reeInverseOffMarked_native_fiber_card_mul_index n Q hQ hx)

end Ree.RationalEquationField
