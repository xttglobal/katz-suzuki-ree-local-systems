/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedNormalizationInverseUpperDifferent
public import Ladic.DvrIdealQuotientLength

/-! The upper different has its exact exponent at the original inverse
normalization prime selected by the marked geometric point. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance markedInverseUpperLength_globalModule (n : ℕ) :
    Module (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  reeInverseNormalizationTower_module n
local instance markedInverseUpperLength_globalSMul (n : ℕ) :
    SMul (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  reeInverseNormalizationTower_smul n

variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)

local instance markedInverseUpperLength_kernelPrime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ

local instance markedInverseUpperLength_primeAlgebra :
    Algebra (reeQuotientInverseNormalization n) (Localization.AtPrime (RingHom.ker φ)) :=
  OreLocalization.instAlgebra
local instance markedInverseUpperLength_primeSMul :
    SMul (reeQuotientInverseNormalization n) (Localization.AtPrime (RingHom.ker φ)) := Algebra.toSMul

include ha

theorem markedInverseUpperPrime_discrete :
    IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker φ)) := by
  letI := markedInverseFullLocalAlgebra n φ ha
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : IsLocalization (RingHom.ker φ).primeCompl (valuationRing n) := by
    have h := markedInverseFullToLocal_localization n φ ha
    simpa only [markedInverseFullToLocal_contractedMaximal] using h
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (IsLocalization.algEquiv (RingHom.ker φ).primeCompl (valuationRing n)
      (Localization.AtPrime (RingHom.ker φ))).toRingEquiv

theorem markedInverseUpperDifferent_native_length :
    Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)
      (RingHom.ker φ) = (markedDifferentExponent n : ℕ∞) := by
  letI := markedInverseFullLocalAlgebra n φ ha
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  let M := ((IsLocalRing.maximalIdeal (valuationRing n)).comap
    (markedInverseFullToLocal n φ ha)).primeCompl
  letI : IsLocalization M (valuationRing n) := markedInverseFullToLocal_localization n φ ha
  have h1 := Ladic.localLocalization_differentLength
    (A := reeIntermediateInverseNormalization n) (B := reeQuotientInverseNormalization n)
    (B' := valuationRing n) M
  have h2 := markedInverseUpperDifferent_localization_length n φ ha
  have h := h1.trans h2
  change Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)
    ((IsLocalRing.maximalIdeal (valuationRing n)).comap
      (markedInverseFullToLocal n φ ha)) = (markedDifferentExponent n : ℕ∞) at h
  simpa only [markedInverseFullToLocal_contractedMaximal] using h

theorem markedInverseUpperDifferent_native_length_eq_originalStalk :
    Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)
      (RingHom.ker φ) = Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (markedPoint n) :=
  (markedInverseUpperDifferent_native_length n φ ha).trans
    (markedGluedCover_differential_length n).symm

theorem markedInverseUpperDifferent_native_pow :
    (differentIdeal (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)).map
      (algebraMap (reeQuotientInverseNormalization n) (Localization.AtPrime (RingHom.ker φ))) =
        IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker φ)) ^
          markedDifferentExponent n := by
  letI := markedInverseUpperPrime_discrete n φ ha
  exact Ladic.dvr_ideal_eq_pow_of_quotient_length _ _
    (markedInverseUpperDifferent_native_length n φ ha)

end Ree.RationalEquationField
