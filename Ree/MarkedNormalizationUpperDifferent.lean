/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedNormalizationBaseLocalization
public import Ree.RationalMarkedDifferentExponent
public import Ladic.NativeDifferentBaseLocalization
public import Ladic.LocalLocalizationIdealLength

/-! The different on the full-over-middle ordinary normalization chart
at the marked point is the marked Borel different. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance markedUpperDifferent_globalAlgebra (n : ℕ) :
    Algebra (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  reeNormalizationTower_algebra n
local instance markedUpperDifferent_globalSMul (n : ℕ) :
    SMul (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  reeNormalizationTower_smul n
local instance markedUpperDifferent_globalModule (n : ℕ) :
    Module (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  reeNormalizationTower_module n

local instance markedUpperDifferent_fractionAlgebra (n : ℕ) :
    Algebra (reeIntermediateNormalization n) (FractionRing (reeQuotientNormalization n)) :=
  OreLocalization.instAlgebra
local instance markedUpperDifferent_fractionSMul (n : ℕ) :
    SMul (reeIntermediateNormalization n) (FractionRing (reeQuotientNormalization n)) :=
  Algebra.toSMul

variable (n : ℕ) (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)

theorem markedOrdinaryUpperDifferent_localization :
    (differentIdeal (reeIntermediateNormalization n) (reeQuotientNormalization n)).map
      (markedOrdinaryFullToLocal n φ ha) =
        differentIdeal (baseValuationRing n) (valuationRing n) := by
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedOrdinaryMiddleLocalAlgebra n φ ha
  letI := markedOrdinaryFullLocalAlgebra n φ ha
  letI := markedOrdinaryMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (valuationRing n) := Algebra.toModule
  letI : IsScalarTower (reeIntermediateNormalization n) (baseValuationRing n) (valuationRing n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower (reeIntermediateNormalization n) (reeQuotientNormalization n)
      (valuationRing n) :=
    IsScalarTower.of_algebraMap_eq' (markedOrdinaryLocalCharts_ring_square n φ ha).symm
  letI : IsScalarTower (reeQuotientNormalization n) (valuationRing n) (embeddedField n) :=
    IsScalarTower.of_algebraMap_eq' (markedOrdinaryFullToLocal_embedding n φ ha).symm
  letI : IsScalarTower (reeIntermediateNormalization n) (baseValuationRing n) (embeddedField n) :=
    IsScalarTower.of_algebraMap_eq' (markedOrdinaryMiddleToLocal_equation_embedding n φ ha).symm
  letI : IsScalarTower (reeIntermediateNormalization n) (valuationRing n) (embeddedField n) :=
    IsScalarTower.of_algebraMap_eq' (markedOrdinaryMiddleFullToLocal_embedding n φ ha).symm
  letI : IsScalarTower (reeIntermediateNormalization n) (baseValuationRing n) (Base n) :=
    IsScalarTower.of_algebraMap_eq' (markedOrdinaryMiddleToLocal_embedding n φ ha).symm
  letI : IsLocalization ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
      (markedOrdinaryMiddleToLocal n φ ha)).primeCompl (baseValuationRing n) :=
    markedOrdinaryMiddleToLocal_localization n φ ha
  letI : IsLocalization (Algebra.algebraMapSubmonoid (reeQuotientNormalization n)
      ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
        (markedOrdinaryMiddleToLocal n φ ha)).primeCompl) (valuationRing n) :=
    markedOrdinaryFull_baseLocalization n φ ha
  letI : Module.IsTorsionFree (reeQuotientNormalization n) (valuationRing n) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun x y h => by
      apply Subtype.ext
      exact (RingHom.congr_fun (markedOrdinaryFullToLocal_embedding n φ ha) x).symm.trans
        ((congrArg (algebraMap (valuationRing n) (embeddedField n)) h).trans
          (RingHom.congr_fun (markedOrdinaryFullToLocal_embedding n φ ha) y))
  have h := Ladic.differentIdeal_baseLocalization
    (A := reeIntermediateNormalization n) (A' := baseValuationRing n)
    (B := reeQuotientNormalization n) (B' := valuationRing n)
    (K := Base n) (L := embeddedField n)
    ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
      (markedOrdinaryMiddleToLocal n φ ha)).primeCompl
  exact h

theorem markedOrdinaryUpperDifferent_localization_pow :
    (differentIdeal (reeIntermediateNormalization n) (reeQuotientNormalization n)).map
      (markedOrdinaryFullToLocal n φ ha) =
        IsLocalRing.maximalIdeal (valuationRing n) ^ markedDifferentExponent n :=
  (markedOrdinaryUpperDifferent_localization n φ ha).trans (markedDifferent_eq_maximalIdeal_pow n)

theorem markedOrdinaryUpperDifferent_localization_length :
    Module.length (valuationRing n) ((valuationRing n) ⧸
      (differentIdeal (reeIntermediateNormalization n) (reeQuotientNormalization n)).map
        (markedOrdinaryFullToLocal n φ ha)) = (markedDifferentExponent n : ℕ∞) := by
  rw [markedOrdinaryUpperDifferent_localization_pow,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

end Ree.RationalEquationField
