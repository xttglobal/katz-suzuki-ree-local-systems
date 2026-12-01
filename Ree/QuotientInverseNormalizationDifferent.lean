/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseNormalizationClosedFiber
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

local instance nativeInvDifferentBaseFullFractionAlgebra (n : ℕ) : Algebra (reeQuotientInversePolynomialRing n) (FractionRing (reeQuotientInverseNormalization n)) :=
  OreLocalization.instAlgebra
local instance nativeInvDifferentBaseFullFractionSMul (n : ℕ) : SMul (reeQuotientInversePolynomialRing n) (FractionRing (reeQuotientInverseNormalization n)) := Algebra.toSMul
local instance nativeInvDifferentBaseFullFractionFaithful (n : ℕ) : FaithfulSMul (reeQuotientInversePolynomialRing n) (FractionRing (reeQuotientInverseNormalization n)) :=
  fraction_faithful (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)
local instance nativeInvDifferentBaseFullFractionFieldAlgebra (n : ℕ) : Algebra (FractionRing (reeQuotientInversePolynomialRing n)) (FractionRing (reeQuotientInverseNormalization n)) :=
  FractionRing.liftAlgebra (reeQuotientInversePolynomialRing n) (FractionRing (reeQuotientInverseNormalization n))

local instance nativeInvDifferentBaseMiddleFractionAlgebra (n : ℕ) : Algebra (reeQuotientInversePolynomialRing n) (FractionRing (reeIntermediateInverseNormalization n)) :=
  OreLocalization.instAlgebra
local instance nativeInvDifferentBaseMiddleFractionSMul (n : ℕ) : SMul (reeQuotientInversePolynomialRing n) (FractionRing (reeIntermediateInverseNormalization n)) := Algebra.toSMul
local instance nativeInvDifferentBaseMiddleFractionFaithful (n : ℕ) : FaithfulSMul (reeQuotientInversePolynomialRing n) (FractionRing (reeIntermediateInverseNormalization n)) :=
  fraction_faithful (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n)
local instance nativeInvDifferentBaseMiddleFractionFieldAlgebra (n : ℕ) : Algebra (FractionRing (reeQuotientInversePolynomialRing n)) (FractionRing (reeIntermediateInverseNormalization n)) :=
  FractionRing.liftAlgebra (reeQuotientInversePolynomialRing n) (FractionRing (reeIntermediateInverseNormalization n))

local instance nativeInvDifferentMiddleFullFractionAlgebra (n : ℕ) : Algebra (reeIntermediateInverseNormalization n) (FractionRing (reeQuotientInverseNormalization n)) :=
  OreLocalization.instAlgebra
local instance nativeInvDifferentMiddleFullFractionSMul (n : ℕ) : SMul (reeIntermediateInverseNormalization n) (FractionRing (reeQuotientInverseNormalization n)) := Algebra.toSMul
local instance nativeInvDifferentMiddleFullFractionFaithful (n : ℕ) : FaithfulSMul (reeIntermediateInverseNormalization n) (FractionRing (reeQuotientInverseNormalization n)) :=
  fraction_faithful (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)
local instance nativeInvDifferentMiddleFullFractionFieldAlgebra (n : ℕ) : Algebra (FractionRing (reeIntermediateInverseNormalization n)) (FractionRing (reeQuotientInverseNormalization n)) :=
  FractionRing.liftAlgebra (reeIntermediateInverseNormalization n) (FractionRing (reeQuotientInverseNormalization n))

instance reeQuotientInverseNormalization_fractionSeparable (n : ℕ) :
    Algebra.IsSeparable (FractionRing (reeQuotientInversePolynomialRing n))
      (FractionRing (reeQuotientInverseNormalization n)) := by
  letI : Algebra.IsSeparable (reeInvariantField n) (embeddedField n) :=
    (IsGaloisGroup.isGalois (ReeMatrixGroup n) (reeInvariantField n) (embeddedField n)).to_isSeparable
  exact Ladic.fractionRing_separable_of_models (A := reeQuotientInversePolynomialRing n)
    (B := reeQuotientInverseNormalization n) (reeInvariantField n) (embeddedField n)

instance reeIntermediateInverseNormalization_fractionSeparable (n : ℕ) :
    Algebra.IsSeparable (FractionRing (reeQuotientInversePolynomialRing n))
      (FractionRing (reeIntermediateInverseNormalization n)) :=
  Ladic.fractionRing_separable_of_models (A := reeQuotientInversePolynomialRing n)
    (B := reeIntermediateInverseNormalization n) (reeInvariantInBase n) (Base n)

private theorem fraction_separable_top (A C B : Type*) [CommRing A] [CommRing C] [CommRing B]
    [IsDomain A] [IsDomain C] [IsDomain B] [Algebra A C] [Algebra C B] [Algebra A B]
    [Module.IsTorsionFree A C] [Module.IsTorsionFree C B] [Module.IsTorsionFree A B]
    [IsScalarTower A C B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)] :
    Algebra.IsSeparable (FractionRing C) (FractionRing B) :=
  Algebra.isSeparable_tower_top_of_isSeparable (FractionRing A) (FractionRing C) (FractionRing B)

instance reeInverseNormalizationBorel_fractionSeparable (n : ℕ) :
    Algebra.IsSeparable (FractionRing (reeIntermediateInverseNormalization n))
      (FractionRing (reeQuotientInverseNormalization n)) :=
  fraction_separable_top (reeQuotientInversePolynomialRing n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)

theorem reeInverseNormalizationTower_different (n : ℕ) :
    differentIdeal (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) =
      differentIdeal (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) *
        (differentIdeal (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n)).map
          (algebraMap (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)) :=
  differentIdeal_eq_differentIdeal_mul_differentIdeal (reeQuotientInversePolynomialRing n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)

theorem reeIntermediateInverseNormalization_different_ne_bot (n : ℕ) :
    differentIdeal (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) ≠ ⊥ :=
  differentIdeal_ne_bot

theorem reeQuotientInversePolynomial_closed_ne_bot (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (fun h => Ideal.polynomial_not_isField
      (MulEquiv.isField h (reeQuotientInversePolynomialEquiv n).toRingEquiv.toMulEquiv))

theorem reeIntermediateInverseNormalization_unramified_iff (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p] :
    Algebra.IsUnramifiedAt (reeQuotientInversePolynomialRing n) Q ↔
      Q.ramificationIdx (reeQuotientInversePolynomialRing n) = 1 :=
  Ladic.closedPrime_unramified_iff_index_one p Q

theorem reeIntermediateInverseNormalization_different_support (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p] :
    Q ∣ differentIdeal (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) ↔
      Q.ramificationIdx (reeQuotientInversePolynomialRing n) ≠ 1 :=
  Ladic.closedPrime_dvd_different_iff_index_ne_one p Q

local instance nativeInvDifferentMiddlePrimeAlgebra (n : ℕ) (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] :
    Algebra (reeIntermediateInverseNormalization n) (Localization.AtPrime Q) := OreLocalization.instAlgebra
local instance nativeInvDifferentMiddlePrimeSMul (n : ℕ) (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] :
    SMul (reeIntermediateInverseNormalization n) (Localization.AtPrime Q) := Algebra.toSMul

theorem reeIntermediateInverseNormalization_localized_different_top (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p] :
    (differentIdeal (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n)).map
      (algebraMap (reeIntermediateInverseNormalization n) (Localization.AtPrime Q)) = ⊤ ↔
        Q.ramificationIdx (reeQuotientInversePolynomialRing n) = 1 :=
  Ladic.closedPrime_localized_different_top_iff_index_one p Q

theorem reeIntermediateInverseNormalization_different_lower_bound (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p] :
    Q ^ (Q.ramificationIdx (reeQuotientInversePolynomialRing n) - 1) ∣
      differentIdeal (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) :=
  Ladic.closedPrime_index_sub_one_dvd_different p
    (reeQuotientInversePolynomial_closed_ne_bot n p) Q

end Ree.RationalEquationField
