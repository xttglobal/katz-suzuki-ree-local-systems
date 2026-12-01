/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentCanonicalLocalization
public import Ladic.PrimeLocalFractionModel
public import Ree.RationalCoordinateZeroFiberDifferent

/-! Canonical simultaneous normalization over a local ring of the
complementary base chart. Its different length retains the original
glued-cover scheme point and the zero-fiber value. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev complementaryBaseLocalRing (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :=
  Localization.AtPrime p.asIdeal

local instance complementaryLocal_baseField (n : ℕ) : Algebra (Base n) (embeddedField n) :=
  (embeddedField n).toSubalgebra.algebra
local instance complementaryLocal_fractionAlgebra (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    Algebra (complementaryBaseLocalRing n p) (Base n) :=
  Ladic.primeLocalFractionAlgebra (infinityBase n) (Base n) p.asIdeal
local instance complementaryLocal_baseTower (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    IsScalarTower (infinityBase n) (complementaryBaseLocalRing n p) (Base n) :=
  Ladic.primeLocalFraction_scalarTower (infinityBase n) (Base n) p.asIdeal
local instance complementaryLocal_fraction (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    IsFractionRing (complementaryBaseLocalRing n p) (Base n) :=
  Ladic.primeLocalFraction_isFractionRing (infinityBase n) (Base n) p.asIdeal
local instance complementaryLocal_fullAlgebra (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    Algebra (complementaryBaseLocalRing n p) (embeddedField n) :=
  ((algebraMap (Base n) (embeddedField n)).comp
    (algebraMap (complementaryBaseLocalRing n p) (Base n))).toAlgebra
local instance complementaryLocal_fullTower (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    IsScalarTower (complementaryBaseLocalRing n p) (Base n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl
local instance complementaryLocal_baseFullTower (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    IsScalarTower (infinityBase n) (complementaryBaseLocalRing n p) (embeddedField n) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  change algebraMap (infinityBase n) (embeddedField n) a =
    algebraMap (Base n) (embeddedField n)
      (algebraMap (complementaryBaseLocalRing n p) (Base n)
        (algebraMap (infinityBase n) (complementaryBaseLocalRing n p) a))
  rw [← IsScalarTower.algebraMap_apply (infinityBase n) (complementaryBaseLocalRing n p) (Base n),
    ← IsScalarTower.algebraMap_apply (infinityBase n) (Base n) (embeddedField n)]

abbrev complementaryLocalNormalization (n : ℕ) (p : PrimeSpectrum (infinityBase n)) : Type :=
  integralClosure (complementaryBaseLocalRing n p) (embeddedField n)

local instance complementaryLocal_normalizationRing (n : ℕ)
    (p : PrimeSpectrum (infinityBase n)) : CommRing (complementaryLocalNormalization n p) :=
  (integralClosure (complementaryBaseLocalRing n p) (embeddedField n)).toCommRing
local instance complementaryLocal_normalizationBaseAlgebra (n : ℕ)
    (p : PrimeSpectrum (infinityBase n)) :
    Algebra (infinityBase n) (complementaryLocalNormalization n p) :=
  ((integralClosure (complementaryBaseLocalRing n p) (embeddedField n)).restrictScalars
    (infinityBase n)).algebra
local instance complementaryLocal_normalizationBaseSMul (n : ℕ)
    (p : PrimeSpectrum (infinityBase n)) :
    SMul (infinityBase n) (complementaryLocalNormalization n p) :=
  (complementaryLocal_normalizationBaseAlgebra n p).toSMul
local instance complementaryLocal_normalizationBaseModule (n : ℕ)
    (p : PrimeSpectrum (infinityBase n)) :
    Module (infinityBase n) (complementaryLocalNormalization n p) := Algebra.toModule
local instance complementaryLocal_normalizationBaseTower (n : ℕ)
    (p : PrimeSpectrum (infinityBase n)) :
    IsScalarTower (infinityBase n) (complementaryBaseLocalRing n p)
      (complementaryLocalNormalization n p) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  apply Subtype.ext
  exact IsScalarTower.algebraMap_apply (infinityBase n) (complementaryBaseLocalRing n p)
    (embeddedField n) a

def complementaryLocalNormalizationMap (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    infinityNormalization n →ₐ[infinityBase n] complementaryLocalNormalization n p :=
  Ladic.normalizationToLocalIntegralClosure

def complementaryLocalDifferent (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    Ideal (complementaryLocalNormalization n p) :=
  Ladic.canonicalLocalClosureDifferent (complementaryBaseLocalRing n p) (Base n) (embeddedField n)

def complementaryLocalDifferentLength (n : ℕ) (p : PrimeSpectrum (infinityBase n))
    (Q : Ideal (complementaryLocalNormalization n p)) [Q.IsPrime] : ℕ∞ :=
  Ladic.localizedIdealQuotientLength (B := complementaryLocalNormalization n p)
    (complementaryLocalDifferent n p) Q

theorem complementaryLocalNormalizationMap_embedding (n : ℕ) (p : PrimeSpectrum (infinityBase n))
    (b : infinityNormalization n) :
    algebraMap (complementaryLocalNormalization n p) (embeddedField n)
      (complementaryLocalNormalizationMap n p b) = algebraMap (infinityNormalization n) (embeddedField n) b :=
  Ladic.normalizationToLocalIntegralClosure_embedding b

theorem complementaryLocalDifferent_map (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    (differentIdeal (infinityBase n) (infinityNormalization n)).map
      (complementaryLocalNormalizationMap n p).toRingHom = complementaryLocalDifferent n p :=
  Ladic.normalizationToLocalIntegralClosure_different (K := Base n) p.asIdeal.primeCompl

theorem complementaryLocalDifferentLength_eq_original_scheme (n : ℕ)
    (p : PrimeSpectrum (infinityBase n)) (Q : Ideal (complementaryLocalNormalization n p)) [Q.IsPrime] :
    complementaryLocalDifferentLength n p Q =
      Ladic.schemeStalkDifferentialLength (gluedCoverMap n)
        (infinityToGlued n (⟨Q.comap (complementaryLocalNormalizationMap n p).toRingHom,
          Ideal.IsPrime.comap _⟩ : infinityChart n)) := by
  have hl := Ladic.normalizationToLocalIntegralClosure_differentLength
    (A := infinityBase n) (D := complementaryBaseLocalRing n p) (B := infinityNormalization n)
    (K := Base n) (L := embeddedField n) p.asIdeal.primeCompl Q
  let P : infinityChart n :=
    ⟨Q.comap (complementaryLocalNormalizationMap n p).toRingHom, Ideal.IsPrime.comap _⟩
  have hs := coordinateInfinityGluedCover_native_different_length n P
  change Ladic.localizedDifferentLength (infinityBase n) (infinityNormalization n) P.asIdeal =
    complementaryLocalDifferentLength n p Q at hl
  exact hl.symm.trans hs.symm

theorem complementaryLocalZeroFiber_different_length (n : ℕ)
    (p : PrimeSpectrum (infinityBase n)) (Q : Ideal (complementaryLocalNormalization n p)) [Q.IsPrime]
    (hQ : infinityParameter n ∈
      Q.comap (complementaryLocalNormalizationMap n p).toRingHom) :
    complementaryLocalDifferentLength n p Q = (q n - 2 : ℕ) :=
  (complementaryLocalDifferentLength_eq_original_scheme n p Q).trans
    (coordinateInfinityZeroFiber_scheme_different_length n _ hQ)

end Ree.RationalEquationField
