/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedNormalizationUpperDifferent
public import Ladic.DvrIdealQuotientLength

/-! The upper different has its exact exponent at the original ordinary
normalization prime selected by the marked geometric point. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance markedUpperLength_globalModule (n : ℕ) :
    Module (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  reeNormalizationTower_module n
local instance markedUpperLength_globalSMul (n : ℕ) :
    SMul (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  reeNormalizationTower_smul n

variable (n : ℕ) (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)

local instance markedUpperLength_kernelPrime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ

local instance markedUpperLength_primeAlgebra :
    Algebra (reeQuotientNormalization n) (Localization.AtPrime (RingHom.ker φ)) :=
  OreLocalization.instAlgebra
local instance markedUpperLength_primeSMul :
    SMul (reeQuotientNormalization n) (Localization.AtPrime (RingHom.ker φ)) := Algebra.toSMul

include ha

theorem markedOrdinaryUpperPrime_discrete :
    IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker φ)) := by
  letI := markedOrdinaryFullLocalAlgebra n φ ha
  letI : SMul (reeQuotientNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientNormalization n) (valuationRing n) := Algebra.toModule
  letI : IsLocalization (RingHom.ker φ).primeCompl (valuationRing n) := by
    have h := markedOrdinaryFullToLocal_localization n φ ha
    simpa only [markedOrdinaryFullToLocal_contractedMaximal] using h
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (IsLocalization.algEquiv (RingHom.ker φ).primeCompl (valuationRing n)
      (Localization.AtPrime (RingHom.ker φ))).toRingEquiv

theorem markedOrdinaryUpperDifferent_native_length :
    Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n)
      (RingHom.ker φ) = (markedDifferentExponent n : ℕ∞) := by
  letI := markedOrdinaryFullLocalAlgebra n φ ha
  letI : SMul (reeQuotientNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientNormalization n) (valuationRing n) := Algebra.toModule
  let M := ((IsLocalRing.maximalIdeal (valuationRing n)).comap
    (markedOrdinaryFullToLocal n φ ha)).primeCompl
  letI : IsLocalization M (valuationRing n) := markedOrdinaryFullToLocal_localization n φ ha
  have h1 := Ladic.localLocalization_differentLength
    (A := reeIntermediateNormalization n) (B := reeQuotientNormalization n)
    (B' := valuationRing n) M
  have h2 := markedOrdinaryUpperDifferent_localization_length n φ ha
  have h := h1.trans h2
  change Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n)
    ((IsLocalRing.maximalIdeal (valuationRing n)).comap
      (markedOrdinaryFullToLocal n φ ha)) = (markedDifferentExponent n : ℕ∞) at h
  simpa only [markedOrdinaryFullToLocal_contractedMaximal] using h

theorem markedOrdinaryUpperDifferent_native_length_eq_originalStalk :
    Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n)
      (RingHom.ker φ) = Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (markedPoint n) :=
  (markedOrdinaryUpperDifferent_native_length n φ ha).trans
    (markedGluedCover_differential_length n).symm

theorem markedOrdinaryUpperDifferent_native_pow :
    (differentIdeal (reeIntermediateNormalization n) (reeQuotientNormalization n)).map
      (algebraMap (reeQuotientNormalization n) (Localization.AtPrime (RingHom.ker φ))) =
        IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker φ)) ^
          markedDifferentExponent n := by
  letI := markedOrdinaryUpperPrime_discrete n φ ha
  exact Ladic.dvr_ideal_eq_pow_of_quotient_length _ _
    (markedOrdinaryUpperDifferent_native_length n φ ha)

end Ree.RationalEquationField
