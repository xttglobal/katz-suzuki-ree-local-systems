/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateLangSquarefree
public import Ree.RationalCoordinateQEtale
public import Ladic.UnramifiedUniformizerTransfer

/-! The Lang R coordinate is a uniformizer at every complementary
normalization prime containing it. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateLangNormalization_algebra (n : ℕ) :
    Algebra (coordinateRPolynomialRing n) (infinityNormalization n) := coordinateRNormalization_algebra n
local instance coordinateLangNormalization_smul (n : ℕ) :
    SMul (coordinateRPolynomialRing n) (infinityNormalization n) := coordinateRNormalization_smul n
local instance coordinateLangNormalization_module (n : ℕ) :
    Module (coordinateRPolynomialRing n) (infinityNormalization n) := coordinateRNormalization_module n
local instance coordinateLangNormalizationPrime_ring (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    CommRing (Localization.AtPrime P) := OreLocalization.instCommRing
local instance coordinateLangNormalizationPrime_algebra (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    Algebra (infinityNormalization n) (Localization.AtPrime P) := OreLocalization.instAlgebra
local instance coordinateLangNormalizationPrime_smul (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    SMul (infinityNormalization n) (Localization.AtPrime P) :=
  (coordinateLangNormalizationPrime_algebra n P).toSMul
local instance coordinateLangRPrime_algebra (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    Algebra (coordinateRPolynomialRing n) (Localization.AtPrime P) := OreLocalization.instAlgebra
local instance coordinateLangRPrime_smul (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    SMul (coordinateRPolynomialRing n) (Localization.AtPrime P) :=
  (coordinateLangRPrime_algebra n P).toSMul
local instance coordinateLangRPrime_tower (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    IsScalarTower (coordinateRPolynomialRing n) (infinityNormalization n) (Localization.AtPrime P) :=
  IsScalarTower.of_algebraMap_eq' rfl

theorem coordinateRLang_normalization (n : ℕ) :
    algebraMap (coordinateRPolynomialRing n) (infinityNormalization n)
      (coordinateRGenerator n ^ q n - coordinateRGenerator n) =
        infinityR n ^ q n - infinityR n := by
  change coordinateRPolynomialToNormalization n _ = _
  rw [map_sub, map_pow, coordinateRGenerator_normalization]

theorem coordinateInfinityLang_ne_zero (n : ℕ) :
    infinityR n ^ q n - infinityR n ≠ 0 := by
  have hx := coordinateRLang_squarefree n
  have h0 : coordinateRGenerator n ^ q n - coordinateRGenerator n ≠ 0 :=
    fun h => not_squarefree_zero (h ▸ hx)
  intro h
  apply h0
  apply coordinateRPolynomialToNormalization_injective n
  change algebraMap (coordinateRPolynomialRing n) (infinityNormalization n)
    (coordinateRGenerator n ^ q n - coordinateRGenerator n) =
      algebraMap (coordinateRPolynomialRing n) (infinityNormalization n) 0
  rw [coordinateRLang_normalization, map_zero]
  exact h

theorem coordinateInfinityLang_localized_span (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime]
    (hP : infinityR n ^ q n - infinityR n ∈ P) :
    Ideal.span {algebraMap (infinityNormalization n) (Localization.AtPrime P)
      (infinityR n ^ q n - infinityR n)} =
        IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  letI : Algebra.FormallyEtale (infinityNormalization n) (Localization.AtPrime P) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.AtPrime P) P.primeCompl
  letI : Algebra.IsUnramifiedAt (coordinateRPolynomialRing n) P :=
    Algebra.FormallyUnramified.comp (coordinateRPolynomialRing n) (infinityNormalization n)
      (Localization.AtPrime P)
  have hx := coordinateRLang_squarefree n
  have h0 : coordinateRGenerator n ^ q n - coordinateRGenerator n ≠ 0 :=
    fun h => not_squarefree_zero (h ▸ hx)
  have hp : algebraMap (coordinateRPolynomialRing n) (infinityNormalization n)
      (coordinateRGenerator n ^ q n - coordinateRGenerator n) ∈ P := by
    rwa [coordinateRLang_normalization]
  have h := Ladic.unramified_squarefree_localized_span_eq_maximal
    (B := infinityNormalization n) _ hx h0 P hp
  simpa only [IsScalarTower.algebraMap_apply (coordinateRPolynomialRing n)
    (infinityNormalization n) (Localization.AtPrime P), coordinateRLang_normalization] using h

theorem coordinateInfinityLang_localized_span_of_parameter (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] (hP : infinityParameter n ∈ P) :
    Ideal.span {algebraMap (infinityNormalization n) (Localization.AtPrime P)
      (infinityR n ^ q n - infinityR n)} =
        IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  rw [infinityParameter_eq] at hP
  exact coordinateInfinityLang_localized_span n P (Ideal.IsPrime.mem_of_pow_mem inferInstance _ hP)

end Ree.RationalEquationField
