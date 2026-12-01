/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateLowerDifferent
public import Ladic.DedekindDifferentSupport

/-! The different of the complementary normalization is the extended
lower R-coordinate different, since its checked Q layer has unit
different. This gives the exact ideal without completion. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateNormalizationDifferentLower_algebra (n : ℕ) :
    Algebra (infinityBase n) (coordinateRPolynomialRing n) := coordinateRLower_algebra n
local instance coordinateNormalizationDifferentLower_smul (n : ℕ) :
    SMul (infinityBase n) (coordinateRPolynomialRing n) := coordinateRLower_smul n
local instance coordinateNormalizationDifferentLower_module (n : ℕ) :
    Module (infinityBase n) (coordinateRPolynomialRing n) := coordinateRLower_module n
local instance coordinateNormalizationDifferentNormalization_algebra (n : ℕ) :
    Algebra (coordinateRPolynomialRing n) (infinityNormalization n) := coordinateRNormalization_algebra n
local instance coordinateNormalizationDifferentNormalization_smul (n : ℕ) :
    SMul (coordinateRPolynomialRing n) (infinityNormalization n) := coordinateRNormalization_smul n
local instance coordinateNormalizationDifferentNormalization_module (n : ℕ) :
    Module (coordinateRPolynomialRing n) (infinityNormalization n) := coordinateRNormalization_module n
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private theorem fraction_faithful (A B : Type*) [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] :
    FaithfulSMul A (FractionRing B) := by
  letI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance)
  exact FractionRing.instFaithfulSMul A B

local instance coordinateNormalizationDifferentBase_algebra (n : ℕ) :
    Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
local instance coordinateNormalizationDifferentBase_smul (n : ℕ) :
    SMul (Base n) (embeddedField n) := (coordinateNormalizationDifferentBase_algebra n).toSMul
local instance coordinateNormalizationDifferentBase_module (n : ℕ) :
    Module (Base n) (embeddedField n) := Algebra.toModule
local instance coordinateNormalizationDifferentFraction_algebra (n : ℕ) :
    Algebra (infinityBase n) (FractionRing (infinityNormalization n)) := OreLocalization.instAlgebra
local instance coordinateNormalizationDifferentFraction_smul (n : ℕ) :
    SMul (infinityBase n) (FractionRing (infinityNormalization n)) := Algebra.toSMul
local instance coordinateNormalizationDifferentFraction_faithful (n : ℕ) :
    FaithfulSMul (infinityBase n) (FractionRing (infinityNormalization n)) :=
  fraction_faithful (infinityBase n) (infinityNormalization n)
local instance coordinateNormalizationDifferentFractionField_algebra (n : ℕ) :
    Algebra (FractionRing (infinityBase n)) (FractionRing (infinityNormalization n)) :=
  FractionRing.liftAlgebra (infinityBase n) (FractionRing (infinityNormalization n))

instance coordinateInfinityNormalization_fractionSeparable (n : ℕ) :
    Algebra.IsSeparable (FractionRing (infinityBase n))
      (FractionRing (infinityNormalization n)) := by
  letI : Algebra.IsSeparable (Base n) (embeddedField n) :=
    (IsGaloisGroup.isGalois (BorelGroup n) (Base n) (embeddedField n)).to_isSeparable
  exact Ladic.fractionRing_separable_of_models (A := infinityBase n)
    (B := infinityNormalization n) (Base n) (embeddedField n)

private theorem different_tower_unit (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.Finite A B] [Module.Finite A C] [Module.Finite B C]
    [Module.IsTorsionFree A B] [Module.IsTorsionFree A C] [Module.IsTorsionFree B C]
    [Algebra.IsSeparable (FractionRing A) (FractionRing C)]
    (hu : differentIdeal B C = ⊤) :
    differentIdeal A C = (differentIdeal A B).map (algebraMap B C) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal A B C, hu, Ideal.top_mul]

theorem coordinateInfinityNormalization_different (n : ℕ) :
    differentIdeal (infinityBase n) (infinityNormalization n) =
      Ideal.span {(infinityR n ^ q n - infinityR n) ^ (q n - 2)} :=
  (different_tower_unit (infinityBase n) (coordinateRPolynomialRing n) (infinityNormalization n)
    (coordinateQNormalization_different_top n)).trans (coordinateRLower_different_in_normalization n)

local instance coordinateNormalizationDifferentPrime_ring (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    CommRing (Localization.AtPrime P) := OreLocalization.instCommRing

local instance coordinateNormalizationDifferentPrime_algebra (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    Algebra (infinityNormalization n) (Localization.AtPrime P) := OreLocalization.instAlgebra

local instance coordinateNormalizationDifferentPrime_smul (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    SMul (infinityNormalization n) (Localization.AtPrime P) :=
  (coordinateNormalizationDifferentPrime_algebra n P).toSMul

private theorem map_principal (A B : Type*) [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal A) (x : A) (h : I = Ideal.span {x}) :
    I.map f = Ideal.span {f x} := by
  rw [h, Ideal.map_span, Set.image_singleton]

theorem coordinateInfinityNormalization_localized_different (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    (differentIdeal (infinityBase n) (infinityNormalization n)).map
      (algebraMap (infinityNormalization n) (Localization.AtPrime P)) =
      Ideal.span {algebraMap (infinityNormalization n) (Localization.AtPrime P)
        ((infinityR n ^ q n - infinityR n) ^ (q n - 2))} := by
  exact map_principal (infinityNormalization n) (Localization.AtPrime P)
    (algebraMap (infinityNormalization n) (Localization.AtPrime P))
    (differentIdeal (infinityBase n) (infinityNormalization n))
    ((infinityR n ^ q n - infinityR n) ^ (q n - 2))
    (coordinateInfinityNormalization_different n)

end Ree.RationalEquationField
