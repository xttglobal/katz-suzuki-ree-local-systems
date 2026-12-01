/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ComplementaryLocalNormalizationDifferent
public import Ree.OtherMarkedUpperDifferent
public import Mathlib.RingTheory.Localization.Ideal

/-! Every complementary prime lifts to the canonical simultaneous local
normalization over its contracted base prime. In particular every other
marked point has a canonical local prime with different length q-2 and
the original scheme point preserved. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance markedLocal_baseField (n : ℕ) :
    Algebra (Base n) (embeddedField n) := complementaryLocal_baseField n
local instance markedLocal_fractionAlgebra (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    Algebra (complementaryBaseLocalRing n p) (Base n) := complementaryLocal_fractionAlgebra n p
local instance markedLocal_baseTower (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    IsScalarTower (infinityBase n) (complementaryBaseLocalRing n p) (Base n) := complementaryLocal_baseTower n p
local instance markedLocal_fraction (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    IsFractionRing (complementaryBaseLocalRing n p) (Base n) := complementaryLocal_fraction n p
local instance markedLocal_fullAlgebra (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    Algebra (complementaryBaseLocalRing n p) (embeddedField n) := complementaryLocal_fullAlgebra n p
local instance markedLocal_fullTower (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    IsScalarTower (complementaryBaseLocalRing n p) (Base n) (embeddedField n) := complementaryLocal_fullTower n p
local instance markedLocal_baseFullTower (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    IsScalarTower (infinityBase n) (complementaryBaseLocalRing n p) (embeddedField n) := complementaryLocal_baseFullTower n p
local instance markedLocal_normalizationRing (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    CommRing (complementaryLocalNormalization n p) := complementaryLocal_normalizationRing n p
local instance markedLocal_normalizationBaseAlgebra (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    Algebra (infinityBase n) (complementaryLocalNormalization n p) := complementaryLocal_normalizationBaseAlgebra n p
local instance markedLocal_normalizationBaseSMul (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    SMul (infinityBase n) (complementaryLocalNormalization n p) := complementaryLocal_normalizationBaseSMul n p
local instance markedLocal_normalizationBaseModule (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    Module (infinityBase n) (complementaryLocalNormalization n p) := complementaryLocal_normalizationBaseModule n p
local instance markedLocal_normalizationBaseTower (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    IsScalarTower (infinityBase n) (complementaryBaseLocalRing n p) (complementaryLocalNormalization n p) := complementaryLocal_normalizationBaseTower n p
local instance markedLocal_sourceAlgebra (n : ℕ) :
    Algebra (infinityBase n) (infinityNormalization n) := infinityNormalization_algebra n
local instance markedLocal_sourceSMul (n : ℕ) :
    SMul (infinityBase n) (infinityNormalization n) := infinityNormalization_smul n
local instance markedLocal_sourceModule (n : ℕ) :
    Module (infinityBase n) (infinityNormalization n) := infinityNormalization_module n

def complementaryContractedBasePrime (n : ℕ) (P : infinityChart n) :
    PrimeSpectrum (infinityBase n) :=
  PrimeSpectrum.comap (algebraMap (infinityBase n) (infinityNormalization n)) P

theorem complementaryLocalNormalization_localization (n : ℕ)
    (p : PrimeSpectrum (infinityBase n)) :
    letI := (complementaryLocalNormalizationMap n p).toRingHom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (infinityNormalization n) p.asIdeal.primeCompl)
      (complementaryLocalNormalization n p) :=
  Ladic.normalizationToLocalIntegralClosure_localization
    (A := infinityBase n) (D := complementaryBaseLocalRing n p) (B := infinityNormalization n)
    (L := embeddedField n) p.asIdeal.primeCompl

theorem complementaryLocalNormalization_prime_exists (n : ℕ) (P : infinityChart n) :
    ∃ Q : PrimeSpectrum (complementaryLocalNormalization n (complementaryContractedBasePrime n P)),
      PrimeSpectrum.comap
        (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom Q = P := by
  let p := complementaryContractedBasePrime n P
  let E := complementaryLocalNormalization n p
  letI := (complementaryLocalNormalizationMap n p).toRingHom.toAlgebra
  let M := Algebra.algebraMapSubmonoid (infinityNormalization n) p.asIdeal.primeCompl
  letI : IsLocalization M E := complementaryLocalNormalization_localization n p
  have hd : Disjoint (M : Set (infinityNormalization n)) (P.asIdeal : Set (infinityNormalization n)) := by
    rw [Set.disjoint_left]
    intro b hbM hbP
    obtain ⟨a, ha, rfl⟩ := hbM
    exact ha hbP
  let J := P.asIdeal.map (algebraMap (infinityNormalization n) E)
  letI : J.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M E P.asIdeal P.isPrime hd
  refine ⟨⟨J, inferInstance⟩, ?_⟩
  apply PrimeSpectrum.ext
  exact IsLocalization.under_map_of_isPrime_disjoint M E P.isPrime hd

theorem reeOtherMarked_canonicalLocalDifferent (n : ℕ) (x : gluedScheme n)
    (hx : x ∈ reeMarkedOrbit n) (hne : x ≠ markedPoint n) :
    ∃ P : infinityChart n,
      ∃ Q : PrimeSpectrum (complementaryLocalNormalization n (complementaryContractedBasePrime n P)),
        infinityToGlued n P = x ∧
        PrimeSpectrum.comap
          (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom Q = P ∧
        complementaryLocalDifferentLength n (complementaryContractedBasePrime n P) Q.asIdeal =
          (q n - 2 : ℕ) := by
  obtain ⟨P, hP, hz⟩ := reeOtherMarkedPoint_infinity_zero n x hx hne
  obtain ⟨Q, hQ⟩ := complementaryLocalNormalization_prime_exists n P
  have he := congrArg PrimeSpectrum.asIdeal hQ
  change Q.asIdeal.comap
    (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom =
      P.asIdeal at he
  have hzQ : infinityParameter n ∈ Q.asIdeal.comap
      (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom := by
    rw [he]
    exact hz
  exact ⟨P, Q, hP, hQ, complementaryLocalZeroFiber_different_length n _ Q.asIdeal hzQ⟩

end Ree.RationalEquationField
