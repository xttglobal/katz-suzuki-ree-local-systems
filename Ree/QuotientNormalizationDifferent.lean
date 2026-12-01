/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateNormalizationClosedFiber
public import Ladic.DedekindDifferentSupport
public import Mathlib.RingTheory.Polynomial.Basic

/-! The trace-dual different on the finite normalization tower. Every closed middle
prime has the classical support criterion, and each prime exponent in the different is
bounded below by the ramification index minus one. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
set_option backward.isDefEq.respectTransparency false

private theorem fraction_faithful (A B : Type*) [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] :
    FaithfulSMul A (FractionRing B) := by
  letI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance)
  exact FractionRing.instFaithfulSMul A B

local instance nativeOrdDifferentBaseFullFractionAlgebra (n : ℕ) : Algebra (reeQuotientPolynomialRing n) (FractionRing (reeQuotientNormalization n)) :=
  OreLocalization.instAlgebra
local instance nativeOrdDifferentBaseFullFractionSMul (n : ℕ) : SMul (reeQuotientPolynomialRing n) (FractionRing (reeQuotientNormalization n)) := Algebra.toSMul
local instance nativeOrdDifferentBaseFullFractionFaithful (n : ℕ) : FaithfulSMul (reeQuotientPolynomialRing n) (FractionRing (reeQuotientNormalization n)) :=
  fraction_faithful (reeQuotientPolynomialRing n) (reeQuotientNormalization n)
local instance nativeOrdDifferentBaseFullFractionFieldAlgebra (n : ℕ) : Algebra (FractionRing (reeQuotientPolynomialRing n)) (FractionRing (reeQuotientNormalization n)) :=
  FractionRing.liftAlgebra (reeQuotientPolynomialRing n) (FractionRing (reeQuotientNormalization n))

local instance nativeOrdDifferentBaseMiddleFractionAlgebra (n : ℕ) : Algebra (reeQuotientPolynomialRing n) (FractionRing (reeIntermediateNormalization n)) :=
  OreLocalization.instAlgebra
local instance nativeOrdDifferentBaseMiddleFractionSMul (n : ℕ) : SMul (reeQuotientPolynomialRing n) (FractionRing (reeIntermediateNormalization n)) := Algebra.toSMul
local instance nativeOrdDifferentBaseMiddleFractionFaithful (n : ℕ) : FaithfulSMul (reeQuotientPolynomialRing n) (FractionRing (reeIntermediateNormalization n)) :=
  fraction_faithful (reeQuotientPolynomialRing n) (reeIntermediateNormalization n)
local instance nativeOrdDifferentBaseMiddleFractionFieldAlgebra (n : ℕ) : Algebra (FractionRing (reeQuotientPolynomialRing n)) (FractionRing (reeIntermediateNormalization n)) :=
  FractionRing.liftAlgebra (reeQuotientPolynomialRing n) (FractionRing (reeIntermediateNormalization n))

local instance nativeOrdDifferentMiddleFullFractionAlgebra (n : ℕ) : Algebra (reeIntermediateNormalization n) (FractionRing (reeQuotientNormalization n)) :=
  OreLocalization.instAlgebra
local instance nativeOrdDifferentMiddleFullFractionSMul (n : ℕ) : SMul (reeIntermediateNormalization n) (FractionRing (reeQuotientNormalization n)) := Algebra.toSMul
local instance nativeOrdDifferentMiddleFullFractionFaithful (n : ℕ) : FaithfulSMul (reeIntermediateNormalization n) (FractionRing (reeQuotientNormalization n)) :=
  fraction_faithful (reeIntermediateNormalization n) (reeQuotientNormalization n)
local instance nativeOrdDifferentMiddleFullFractionFieldAlgebra (n : ℕ) : Algebra (FractionRing (reeIntermediateNormalization n)) (FractionRing (reeQuotientNormalization n)) :=
  FractionRing.liftAlgebra (reeIntermediateNormalization n) (FractionRing (reeQuotientNormalization n))

instance reeQuotientNormalization_fractionSeparable (n : ℕ) :
    Algebra.IsSeparable (FractionRing (reeQuotientPolynomialRing n))
      (FractionRing (reeQuotientNormalization n)) := by
  letI : Algebra.IsSeparable (reeInvariantField n) (embeddedField n) :=
    (IsGaloisGroup.isGalois (ReeMatrixGroup n) (reeInvariantField n) (embeddedField n)).to_isSeparable
  exact Ladic.fractionRing_separable_of_models (A := reeQuotientPolynomialRing n)
    (B := reeQuotientNormalization n) (reeInvariantField n) (embeddedField n)

instance reeIntermediateNormalization_fractionSeparable (n : ℕ) :
    Algebra.IsSeparable (FractionRing (reeQuotientPolynomialRing n))
      (FractionRing (reeIntermediateNormalization n)) :=
  Ladic.fractionRing_separable_of_models (A := reeQuotientPolynomialRing n)
    (B := reeIntermediateNormalization n) (reeInvariantInBase n) (Base n)

private theorem fraction_separable_top (A C B : Type*) [CommRing A] [CommRing C] [CommRing B]
    [IsDomain A] [IsDomain C] [IsDomain B] [Algebra A C] [Algebra C B] [Algebra A B]
    [Module.IsTorsionFree A C] [Module.IsTorsionFree C B] [Module.IsTorsionFree A B]
    [IsScalarTower A C B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)] :
    Algebra.IsSeparable (FractionRing C) (FractionRing B) :=
  Algebra.isSeparable_tower_top_of_isSeparable (FractionRing A) (FractionRing C) (FractionRing B)

instance reeNormalizationBorel_fractionSeparable (n : ℕ) :
    Algebra.IsSeparable (FractionRing (reeIntermediateNormalization n))
      (FractionRing (reeQuotientNormalization n)) :=
  fraction_separable_top (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n)

theorem reeNormalizationTower_different (n : ℕ) :
    differentIdeal (reeQuotientPolynomialRing n) (reeQuotientNormalization n) =
      differentIdeal (reeIntermediateNormalization n) (reeQuotientNormalization n) *
        (differentIdeal (reeQuotientPolynomialRing n) (reeIntermediateNormalization n)).map
          (algebraMap (reeIntermediateNormalization n) (reeQuotientNormalization n)) :=
  differentIdeal_eq_differentIdeal_mul_differentIdeal (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n)

theorem reeIntermediateNormalization_different_ne_bot (n : ℕ) :
    differentIdeal (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) ≠ ⊥ :=
  differentIdeal_ne_bot

theorem reeQuotientPolynomial_closed_ne_bot (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (fun h => Ideal.polynomial_not_isField
      (MulEquiv.isField h (reeQuotientPolynomialEquiv n).toRingEquiv.toMulEquiv))

theorem reeIntermediateNormalization_unramified_iff (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p] :
    Algebra.IsUnramifiedAt (reeQuotientPolynomialRing n) Q ↔
      Q.ramificationIdx (reeQuotientPolynomialRing n) = 1 :=
  Ladic.closedPrime_unramified_iff_index_one p Q

theorem reeIntermediateNormalization_different_support (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p] :
    Q ∣ differentIdeal (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) ↔
      Q.ramificationIdx (reeQuotientPolynomialRing n) ≠ 1 :=
  Ladic.closedPrime_dvd_different_iff_index_ne_one p Q

local instance nativeOrdDifferentMiddlePrimeAlgebra (n : ℕ) (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] :
    Algebra (reeIntermediateNormalization n) (Localization.AtPrime Q) := OreLocalization.instAlgebra
local instance nativeOrdDifferentMiddlePrimeSMul (n : ℕ) (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] :
    SMul (reeIntermediateNormalization n) (Localization.AtPrime Q) := Algebra.toSMul

theorem reeIntermediateNormalization_localized_different_top (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p] :
    (differentIdeal (reeQuotientPolynomialRing n) (reeIntermediateNormalization n)).map
      (algebraMap (reeIntermediateNormalization n) (Localization.AtPrime Q)) = ⊤ ↔
        Q.ramificationIdx (reeQuotientPolynomialRing n) = 1 :=
  Ladic.closedPrime_localized_different_top_iff_index_one p Q

theorem reeIntermediateNormalization_different_lower_bound (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p] :
    Q ^ (Q.ramificationIdx (reeQuotientPolynomialRing n) - 1) ∣
      differentIdeal (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) :=
  Ladic.closedPrime_index_sub_one_dvd_different p
    (reeQuotientPolynomial_closed_ne_bot n p) Q

end Ree.RationalEquationField
