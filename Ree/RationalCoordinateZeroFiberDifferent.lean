/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateLangUniformizer
public import Ree.RationalCoordinateNormalizationSchemeDifferent
public import Ladic.LocalizedPrincipalDifferentLength

/-! At every point of the complementary zero fiber, the original upper
quotient scheme has differential length q-2. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateZeroBaseFull_algebra (n : ℕ) : Algebra (Base n) (embeddedField n) :=
  (embeddedField n).toSubalgebra.algebra
local instance coordinateZeroBaseFull_smul (n : ℕ) : SMul (Base n) (embeddedField n) :=
  (coordinateZeroBaseFull_algebra n).toSMul
local instance coordinateZeroBaseFull_module (n : ℕ) : Module (Base n) (embeddedField n) := Algebra.toModule
local instance coordinateZeroBaseNormalization_algebra (n : ℕ) :
    Algebra (infinityBase n) (infinityNormalization n) := infinityNormalization_algebra n
local instance coordinateZeroBaseNormalization_smul (n : ℕ) :
    SMul (infinityBase n) (infinityNormalization n) := infinityNormalization_smul n
local instance coordinateZeroBaseNormalization_module (n : ℕ) :
    Module (infinityBase n) (infinityNormalization n) := infinityNormalization_module n
local instance coordinateZeroPrime_ring (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    CommRing (Localization.AtPrime P) := OreLocalization.instCommRing
local instance coordinateZeroPrime_algebra (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    Algebra (infinityNormalization n) (Localization.AtPrime P) := OreLocalization.instAlgebra
local instance coordinateZeroPrime_smul (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    SMul (infinityNormalization n) (Localization.AtPrime P) :=
  (coordinateZeroPrime_algebra n P).toSMul

theorem coordinateInfinityZeroFiber_native_different_length (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] (hP : infinityParameter n ∈ P) :
    Ladic.localizedDifferentLength (infinityBase n) (infinityNormalization n) P = (q n - 2 : ℕ) := by
  have hLang : infinityR n ^ q n - infinityR n ∈ P := by
    rw [infinityParameter_eq] at hP
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance _ hP
  have h0 : P ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hLang
    exact coordinateInfinityLang_ne_zero n hLang
  exact Ladic.principalLocalizedDifferentLength P h0 _ (q n - 2)
    (coordinateInfinityNormalization_different n)
    (coordinateInfinityLang_localized_span_of_parameter n P hP)

theorem coordinateInfinityZeroFiber_scheme_different_length (n : ℕ)
    (P : infinityChart n) (hP : infinityParameter n ∈ P.asIdeal) :
    Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (infinityToGlued n P) = (q n - 2 : ℕ) :=
  (coordinateInfinityGluedCover_native_different_length n P).trans
    (coordinateInfinityZeroFiber_native_different_length n P.asIdeal hP)

end Ree.RationalEquationField
