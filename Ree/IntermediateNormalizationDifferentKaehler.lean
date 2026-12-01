/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseNormalizationMonogenic
public import Ladic.MonogenicDifferentKaehler
public import Ladic.KaehlerAnnihilator

/-! The trace-dual different equals the annihilator of the relative
Kähler module on both intermediate normalization charts. All monogenic,
finite, normal and separable hypotheses are discharged by the concrete
Ree constructions. -/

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

local instance (n : ℕ) : Algebra (reeQuotientPolynomialRing n) (FractionRing (reeIntermediateNormalization n)) :=
  OreLocalization.instAlgebra
local instance (n : ℕ) : SMul (reeQuotientPolynomialRing n) (FractionRing (reeIntermediateNormalization n)) := Algebra.toSMul
local instance (n : ℕ) : FaithfulSMul (reeQuotientPolynomialRing n) (FractionRing (reeIntermediateNormalization n)) :=
  fraction_faithful (reeQuotientPolynomialRing n) (reeIntermediateNormalization n)
local instance (n : ℕ) : Algebra (FractionRing (reeQuotientPolynomialRing n)) (FractionRing (reeIntermediateNormalization n)) :=
  FractionRing.liftAlgebra (reeQuotientPolynomialRing n) (FractionRing (reeIntermediateNormalization n))

local instance (n : ℕ) : Algebra (reeQuotientInversePolynomialRing n) (FractionRing (reeIntermediateInverseNormalization n)) :=
  OreLocalization.instAlgebra
local instance (n : ℕ) : SMul (reeQuotientInversePolynomialRing n) (FractionRing (reeIntermediateInverseNormalization n)) := Algebra.toSMul
local instance (n : ℕ) : FaithfulSMul (reeQuotientInversePolynomialRing n) (FractionRing (reeIntermediateInverseNormalization n)) :=
  fraction_faithful (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n)
local instance (n : ℕ) : Algebra (FractionRing (reeQuotientInversePolynomialRing n)) (FractionRing (reeIntermediateInverseNormalization n)) :=
  FractionRing.liftAlgebra (reeQuotientInversePolynomialRing n) (FractionRing (reeIntermediateInverseNormalization n))

private theorem different_kaehler_of_exists (A K B L : Type*)
    [CommRing A] [Field K] [CommRing B] [Field L]
    [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing B L]
    [FiniteDimensional K L] [IsDomain A] [IsFractionRing A K]
    [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
    [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]
    (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤) :
    differentIdeal A B = Ladic.kaehlerAnnihilator A B := by
  obtain ⟨x, hx⟩ := hgen
  exact Ladic.differentIdeal_eq_annihilator_kaehler_of_adjoin (K := K) (L := L) x hx

theorem reeIntermediateNormalization_different_eq_kaehler (n : ℕ) :
    differentIdeal (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) =
      Ladic.kaehlerAnnihilator (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) := by
  exact different_kaehler_of_exists (reeQuotientPolynomialRing n) (reeInvariantInBase n)
    (reeIntermediateNormalization n) (Base n) (reeIntermediateNormalization_monogenic n)

theorem reeIntermediateInverseNormalization_different_eq_kaehler (n : ℕ) :
    differentIdeal (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) =
      Ladic.kaehlerAnnihilator (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) := by
  exact different_kaehler_of_exists (reeQuotientInversePolynomialRing n) (reeInvariantInBase n)
    (reeIntermediateInverseNormalization n) (Base n) (reeIntermediateInverseNormalization_monogenic n)

end Ree.RationalEquationField
