/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateQEtale
public import Ladic.MonogenicNativeKaehlerEquiv
public import Ladic.LocalizedCyclicKaehler
public import Ladic.MonogenicLocalizedDifferent

/-! The complementary normalization's relative Kähler module is the quotient
by its different, globally and on localizations. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateKaehlerBaseFull_algebra (n : ℕ) :
    Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
local instance coordinateKaehlerBaseFull_smul (n : ℕ) :
    SMul (Base n) (embeddedField n) := (coordinateKaehlerBaseFull_algebra n).toSMul
local instance coordinateKaehlerBaseFull_module (n : ℕ) :
    Module (Base n) (embeddedField n) := Algebra.toModule
local instance coordinateKaehlerBaseNormalization_algebra (n : ℕ) :
    Algebra (infinityBase n) (infinityNormalization n) := infinityNormalization_algebra n
local instance coordinateKaehlerBaseNormalization_smul (n : ℕ) :
    SMul (infinityBase n) (infinityNormalization n) := infinityNormalization_smul n
local instance coordinateKaehlerBaseNormalization_module (n : ℕ) :
    Module (infinityBase n) (infinityNormalization n) := infinityNormalization_module n

local instance coordinateKaehlerLower_algebra (n : ℕ) :
    Algebra (infinityBase n) (coordinateRPolynomialRing n) := coordinateRLower_algebra n
local instance coordinateKaehlerLower_smul (n : ℕ) :
    SMul (infinityBase n) (coordinateRPolynomialRing n) := coordinateRLower_smul n
local instance coordinateKaehlerLower_module (n : ℕ) :
    Module (infinityBase n) (coordinateRPolynomialRing n) := coordinateRLower_module n
local instance coordinateKaehlerNormalization_algebra (n : ℕ) :
    Algebra (coordinateRPolynomialRing n) (infinityNormalization n) := coordinateRNormalization_algebra n
local instance coordinateKaehlerNormalization_smul (n : ℕ) :
    SMul (coordinateRPolynomialRing n) (infinityNormalization n) := coordinateRNormalization_smul n
local instance coordinateKaehlerNormalization_module (n : ℕ) :
    Module (coordinateRPolynomialRing n) (infinityNormalization n) := coordinateRNormalization_module n

@[reducible] def nativeSelfModule (A : Type*) [CommRing A] : Module A A := inferInstance
@[reducible] def nativeQuotientModule (A : Type*) [CommRing A] (I : Ideal A) :
    Module A (A ⧸ I) := inferInstance

local instance coordinateKaehlerSelf_module (n : ℕ) :
    Module (infinityNormalization n) (infinityNormalization n) :=
  nativeSelfModule (infinityNormalization n)
local instance coordinateKaehlerSelf_smul (n : ℕ) :
    SMul (infinityNormalization n) (infinityNormalization n) :=
  (coordinateKaehlerSelf_module n).toSMul
local instance coordinateKaehlerQuotient_module (n : ℕ) (I : Ideal (infinityNormalization n)) :
    Module (infinityNormalization n) (infinityNormalization n ⧸ I) :=
  nativeQuotientModule (infinityNormalization n) I
local instance coordinateKaehlerQuotient_smul (n : ℕ) (I : Ideal (infinityNormalization n)) :
    SMul (infinityNormalization n) (infinityNormalization n ⧸ I) :=
  (coordinateKaehlerQuotient_module n I).toSMul

@[reducible] def nativeKaehlerModule (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    Module B Ω[B⁄A] := inferInstance

local instance coordinateKaehlerNative_module (n : ℕ) :
    Module (infinityNormalization n) Ω[infinityNormalization n⁄infinityBase n] :=
  nativeKaehlerModule (infinityBase n) (infinityNormalization n)
local instance coordinateKaehlerNative_smul (n : ℕ) :
    SMul (infinityNormalization n) Ω[infinityNormalization n⁄infinityBase n] :=
  (coordinateKaehlerNative_module n).toSMul

private theorem etale_cyclic_kaehler (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Algebra.FormallyEtale B C] (I : Ideal B) (J : Ideal C)
    (e : Ω[B⁄A] ≃ₗ[B] B ⧸ I) (h : J = I.map (algebraMap B C)) :
    Nonempty (Ω[C⁄A] ≃ₗ[C] C ⧸ J) := by
  rw [h]
  exact ⟨Ladic.localizedCyclicKaehlerEquiv A B C I e⟩

theorem coordinateInfinityNormalization_kaehler (n : ℕ) :
    Nonempty (Ω[infinityNormalization n⁄infinityBase n] ≃ₗ[infinityNormalization n]
      infinityNormalization n ⧸ differentIdeal (infinityBase n) (infinityNormalization n)) := by
  exact etale_cyclic_kaehler (infinityBase n) (coordinateRPolynomialRing n) (infinityNormalization n)
    (differentIdeal (infinityBase n) (coordinateRPolynomialRing n))
    (differentIdeal (infinityBase n) (infinityNormalization n))
    (Ladic.monogenicNativeKaehlerEquiv (K := Base n) (L := coordinateRField n)
      (coordinateRGenerator n) (coordinateRGenerator_adjoin n))
    ((coordinateInfinityNormalization_different n).trans
      (coordinateRLower_different_in_normalization n).symm)

private theorem quotient_annihilator (B M : Type*) [CommRing B] [AddCommGroup M] [Module B M]
    (I : Ideal B) (e : M ≃ₗ[B] B ⧸ I) : Module.annihilator B M = I := by
  rw [e.annihilator_eq, Ideal.annihilator_quotient]

theorem coordinateInfinityNormalization_kaehler_annihilator (n : ℕ) :
    Module.annihilator (infinityNormalization n) Ω[infinityNormalization n⁄infinityBase n] =
      differentIdeal (infinityBase n) (infinityNormalization n) := by
  obtain ⟨e⟩ := coordinateInfinityNormalization_kaehler n
  exact quotient_annihilator (infinityNormalization n)
    Ω[infinityNormalization n⁄infinityBase n] _ e

local instance coordinateKaehlerPrime_ring (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    CommRing (Localization.AtPrime P) := OreLocalization.instCommRing
local instance coordinateKaehlerPrime_algebra (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    Algebra (infinityNormalization n) (Localization.AtPrime P) := OreLocalization.instAlgebra
local instance coordinateKaehlerPrime_smul (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    SMul (infinityNormalization n) (Localization.AtPrime P) :=
  (coordinateKaehlerPrime_algebra n P).toSMul
local instance coordinateKaehlerPrimeBase_algebra (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    Algebra (infinityBase n) (Localization.AtPrime P) := OreLocalization.instAlgebra
local instance coordinateKaehlerPrimeBase_smul (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    SMul (infinityBase n) (Localization.AtPrime P) := Algebra.toSMul

local instance coordinateKaehlerNativePrime_module (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    Module (Localization.AtPrime P) Ω[Localization.AtPrime P⁄infinityBase n] :=
  nativeKaehlerModule (infinityBase n) (Localization.AtPrime P)
local instance coordinateKaehlerNativePrime_smul (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    SMul (Localization.AtPrime P) Ω[Localization.AtPrime P⁄infinityBase n] :=
  (coordinateKaehlerNativePrime_module n P).toSMul

local instance coordinateKaehlerPrime_tower (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    IsScalarTower (infinityBase n) (infinityNormalization n) (Localization.AtPrime P) :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem etale_cyclic_from_nonempty (A B C : Type*)
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Algebra.FormallyEtale B C] (I : Ideal B)
    (h : Nonempty (Ω[B⁄A] ≃ₗ[B] B ⧸ I)) :
    Nonempty (Ω[C⁄A] ≃ₗ[C] C ⧸ I.map (algebraMap B C)) := by
  obtain ⟨e⟩ := h
  exact ⟨Ladic.localizedCyclicKaehlerEquiv A B C I e⟩

theorem coordinateInfinityNormalization_localized_kaehler (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    Nonempty (Ω[Localization.AtPrime P⁄infinityBase n] ≃ₗ[Localization.AtPrime P]
      Localization.AtPrime P ⧸ (differentIdeal (infinityBase n) (infinityNormalization n)).map
        (algebraMap (infinityNormalization n) (Localization.AtPrime P))) := by
  letI : Algebra.FormallyEtale (infinityNormalization n) (Localization.AtPrime P) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.AtPrime P) P.primeCompl
  exact etale_cyclic_from_nonempty (infinityBase n) (infinityNormalization n)
    (Localization.AtPrime P) _ (coordinateInfinityNormalization_kaehler n)

theorem coordinateInfinityNormalization_localized_kaehler_length (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsPrime] :
    Module.length (Localization.AtPrime P) Ω[Localization.AtPrime P⁄infinityBase n] =
      Ladic.localizedDifferentLength (infinityBase n) (infinityNormalization n) P := by
  obtain ⟨e⟩ := coordinateInfinityNormalization_localized_kaehler n P
  exact e.length_eq

end Ree.RationalEquationField
