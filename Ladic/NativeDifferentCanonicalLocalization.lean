/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentBaseLocalizationLength
public import Ladic.IntegralClosureLocalization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! A finite normalization maps canonically to the integral closure of
its localized base in the same field. This constructs the simultaneous
localization model and transports different ideals and lengths. -/
@[expose] public noncomputable section
namespace Ladic
variable {A D B L : Type*} [CommRing A] [CommRing D] [CommRing B] [Field L]
  [Algebra A D] [Algebra A B] [Algebra A L] [Algebra D L] [Algebra B L]
  [IsScalarTower A D L] [IsScalarTower A B L] [IsIntegralClosure B A L]

def normalizationToLocalIntegralClosure : B →ₐ[A] integralClosure D L :=
  (IsScalarTower.toAlgHom A B L).codRestrict ((integralClosure D L).restrictScalars A) fun b =>
    (show IsIntegral A (algebraMap B L b) from
      IsIntegralClosure.isIntegral_iff.mpr ⟨b, rfl⟩).tower_top

theorem normalizationToLocalIntegralClosure_embedding (b : B) :
    algebraMap (integralClosure D L) L
      (normalizationToLocalIntegralClosure (A := A) (D := D) b) =
        algebraMap B L b := rfl

abbrev normalizationLocalClosureAlgebra : Algebra B (integralClosure D L) :=
  (normalizationToLocalIntegralClosure (A := A) (D := D) (B := B)).toRingHom.toAlgebra

private theorem normalizationLocalClosure_baseTower :
    letI := normalizationLocalClosureAlgebra (A := A) (D := D) (B := B) (L := L)
    IsScalarTower A B (integralClosure D L) := by
  letI := normalizationLocalClosureAlgebra (A := A) (D := D) (B := B) (L := L)
  exact IsScalarTower.of_algebraMap_eq fun a =>
    (normalizationToLocalIntegralClosure (A := A) (D := D) (B := B)).commutes a |>.symm

private theorem normalizationLocalClosure_fieldTower :
    letI := normalizationLocalClosureAlgebra (A := A) (D := D) (B := B) (L := L)
    IsScalarTower B (integralClosure D L) L := by
  letI := normalizationLocalClosureAlgebra (A := A) (D := D) (B := B) (L := L)
  exact IsScalarTower.of_algebraMap_eq fun b => rfl

variable (M : Submonoid A) [IsLocalization M D]

include M in
theorem normalizationToLocalIntegralClosure_localization :
    letI := normalizationLocalClosureAlgebra (A := A) (D := D) (B := B) (L := L)
    IsLocalization (Algebra.algebraMapSubmonoid B M) (integralClosure D L) := by
  letI := normalizationLocalClosureAlgebra (A := A) (D := D) (B := B) (L := L)
  letI := normalizationLocalClosure_baseTower (A := A) (D := D) (B := B) (L := L)
  letI := normalizationLocalClosure_fieldTower (A := A) (D := D) (B := B) (L := L)
  exact integralClosure_localization A D B (integralClosure D L) L M

variable {K : Type*} [Field K] [Algebra A K] [Algebra D K] [Algebra K L]
  [IsScalarTower A D K] [IsScalarTower A K L] [IsScalarTower D K L]
  [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain D] [IsDedekindDomain B]
  [IsFractionRing A K] [IsFractionRing D K] [IsFractionRing B L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [Module.Finite A B] [Module.IsTorsionFree A B]

private theorem normalizationLocalClosure_torsionFree :
    letI := normalizationLocalClosureAlgebra (A := A) (D := D) (B := B) (L := L)
    Module.IsTorsionFree B (integralClosure D L) := by
  letI := normalizationLocalClosureAlgebra (A := A) (D := D) (B := B) (L := L)
  apply Module.isTorsionFree_iff_algebraMap_injective.mpr
  intro x y h
  apply FaithfulSMul.algebraMap_injective B L
  exact congrArg (algebraMap (integralClosure D L) L) h

theorem localIntegralClosure_torsionFreeBase
    (D K L : Type*) [CommRing D] [Field K] [Field L]
    [IsDomain D] [Algebra D K] [IsFractionRing D K] [Algebra D L] [Algebra K L]
    [IsScalarTower D K L] : Module.IsTorsionFree D (integralClosure D L) := by
  letI : Module.IsTorsionFree D L := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun x y h => FaithfulSMul.algebraMap_injective D K
      (FaithfulSMul.algebraMap_injective K L
        (by simpa only [← IsScalarTower.algebraMap_apply D K L] using h)))
  exact IsIntegralClosure.isTorsionFree (R := D) (A := integralClosure D L) (B := L)

/-- The different of the canonical localized integral closure. -/
def canonicalLocalClosureDifferent (D K L : Type*) [CommRing D] [Field K] [Field L]
    [IsDedekindDomain D] [Algebra D K] [IsFractionRing D K] [Algebra D L] [Algebra K L]
    [IsScalarTower D K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Ideal (integralClosure D L) :=
  letI : IsDedekindDomain (integralClosure D L) := integralClosure.isDedekindDomain D K L
  letI := localIntegralClosure_torsionFreeBase D K L
  differentIdeal D (integralClosure D L)

def canonicalLocalClosureDifferentLength (D K L : Type*) [CommRing D] [Field K] [Field L]
    [IsDedekindDomain D] [Algebra D K] [IsFractionRing D K] [Algebra D L] [Algebra K L]
    [IsScalarTower D K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (Q : Ideal (integralClosure D L)) [Q.IsPrime] : ℕ∞ :=
  localizedIdealQuotientLength (canonicalLocalClosureDifferent D K L) Q

include M K in
theorem normalizationToLocalIntegralClosure_different :
    (differentIdeal A B).map
      (normalizationToLocalIntegralClosure (A := A) (D := D) (B := B)).toRingHom =
        canonicalLocalClosureDifferent D K L := by
  letI := normalizationLocalClosureAlgebra (A := A) (D := D) (B := B) (L := L)
  letI := normalizationLocalClosure_baseTower (A := A) (D := D) (B := B) (L := L)
  letI := normalizationLocalClosure_fieldTower (A := A) (D := D) (B := B) (L := L)
  letI : IsFractionRing (integralClosure D L) L :=
    integralClosure.isFractionRing_of_finite_extension K L
  letI : IsDedekindDomain (integralClosure D L) := integralClosure.isDedekindDomain D K L
  letI := localIntegralClosure_torsionFreeBase D K L
  letI := normalizationLocalClosure_torsionFree (A := A) (D := D) (B := B) (L := L)
  letI := normalizationToLocalIntegralClosure_localization (A := A) (D := D) (B := B) (L := L) M
  exact differentIdeal_baseLocalization (A := A) (A' := D) (B := B)
    (B' := integralClosure D L) (K := K) (L := L) M

include M K in
theorem normalizationToLocalIntegralClosure_differentLength
    (Q : Ideal (integralClosure D L)) [Q.IsPrime] :
    localizedDifferentLength A B
      (Q.comap (normalizationToLocalIntegralClosure (A := A) (D := D) (B := B)).toRingHom) =
        canonicalLocalClosureDifferentLength D K L Q := by
  letI := normalizationLocalClosureAlgebra (A := A) (D := D) (B := B) (L := L)
  letI := normalizationLocalClosure_baseTower (A := A) (D := D) (B := B) (L := L)
  letI := normalizationLocalClosure_fieldTower (A := A) (D := D) (B := B) (L := L)
  letI : IsFractionRing (integralClosure D L) L :=
    integralClosure.isFractionRing_of_finite_extension K L
  letI : IsDedekindDomain (integralClosure D L) := integralClosure.isDedekindDomain D K L
  letI := localIntegralClosure_torsionFreeBase D K L
  letI := normalizationLocalClosure_torsionFree (A := A) (D := D) (B := B) (L := L)
  letI := normalizationToLocalIntegralClosure_localization (A := A) (D := D) (B := B) (L := L) M
  exact localizedDifferentLength_baseLocalization (A := A) (A' := D) (B := B)
    (B' := integralClosure D L) (K := K) (L := L) M Q

end Ladic
