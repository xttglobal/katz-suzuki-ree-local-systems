/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedNormalizationInverseBaseLocalization
public import Ree.RationalMarkedDifferentExponent
public import Ladic.NativeDifferentBaseLocalization
public import Ladic.LocalLocalizationIdealLength

/-! The different on the full-over-middle inverse normalization chart at
the marked point is the marked Borel different. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance markedInverseUpperDifferent_globalAlgebra (n : ℕ) :
    Algebra (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  reeInverseNormalizationTower_algebra n
local instance markedInverseUpperDifferent_globalSMul (n : ℕ) :
    SMul (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  reeInverseNormalizationTower_smul n
local instance markedInverseUpperDifferent_globalModule (n : ℕ) :
    Module (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  reeInverseNormalizationTower_module n

local instance markedInverseUpperDifferent_fractionAlgebra (n : ℕ) :
    Algebra (reeIntermediateInverseNormalization n) (FractionRing (reeQuotientInverseNormalization n)) :=
  OreLocalization.instAlgebra
local instance markedInverseUpperDifferent_fractionSMul (n : ℕ) :
    SMul (reeIntermediateInverseNormalization n) (FractionRing (reeQuotientInverseNormalization n)) :=
  Algebra.toSMul

variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)

private theorem markedInverseUpperDifferent_towerFullLocal :
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  IsScalarTower (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) (valuationRing n) := by
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  exact IsScalarTower.of_algebraMap_eq' (markedInverseLocalCharts_ring_square n φ ha).symm

private theorem markedInverseUpperDifferent_towerFullField :
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  IsScalarTower (reeQuotientInverseNormalization n) (valuationRing n) (embeddedField n) := by
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  exact IsScalarTower.of_algebraMap_eq' (markedInverseFullToLocal_embedding n φ ha).symm

private theorem markedInverseUpperDifferent_towerMiddleBaseField :
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  IsScalarTower (reeIntermediateInverseNormalization n) (baseValuationRing n) (embeddedField n) := by
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  exact IsScalarTower.of_algebraMap_eq' (markedInverseMiddleToLocal_equation_embedding n φ ha).symm

private theorem markedInverseUpperDifferent_towerMiddleLocalField :
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  IsScalarTower (reeIntermediateInverseNormalization n) (valuationRing n) (embeddedField n) := by
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  exact IsScalarTower.of_algebraMap_eq' (markedInverseMiddleFullToLocal_embedding n φ ha).symm

private theorem markedInverseUpperDifferent_towerMiddleBaseFraction :
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  IsScalarTower (reeIntermediateInverseNormalization n) (baseValuationRing n) (Base n) := by
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  exact IsScalarTower.of_algebraMap_eq' (markedInverseMiddleToLocal_embedding n φ ha).symm

private theorem markedInverseUpperDifferent_torsionFreeFullLocal :
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  Module.IsTorsionFree (reeQuotientInverseNormalization n) (valuationRing n) := by
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  exact
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun x y h => by
      apply Subtype.ext
      exact (RingHom.congr_fun (markedInverseFullToLocal_embedding n φ ha) x).symm.trans
        ((congrArg (algebraMap (valuationRing n) (embeddedField n)) h).trans
          (RingHom.congr_fun (markedInverseFullToLocal_embedding n φ ha) y))

private theorem markedInverseUpperDifferent_localization_algebraMap :
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  (differentIdeal (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)).map
    (algebraMap (reeQuotientInverseNormalization n) (valuationRing n)) =
      differentIdeal (baseValuationRing n) (valuationRing n) := by
  letI : Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra
  letI := markedInverseMiddleLocalAlgebra n φ ha
  letI := markedInverseFullLocalAlgebra n φ ha
  letI := markedInverseMiddleFullLocalAlgebra n φ ha
  letI : SMul (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (baseValuationRing n) := Algebra.toModule
  letI : SMul (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeQuotientInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : SMul (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (valuationRing n) := Algebra.toModule
  letI : IsScalarTower (reeIntermediateInverseNormalization n) (baseValuationRing n) (valuationRing n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)
      (valuationRing n) :=
    markedInverseUpperDifferent_towerFullLocal n φ ha
  letI : IsScalarTower (reeQuotientInverseNormalization n) (valuationRing n) (embeddedField n) :=
    markedInverseUpperDifferent_towerFullField n φ ha
  letI : IsScalarTower (reeIntermediateInverseNormalization n) (baseValuationRing n) (embeddedField n) :=
    markedInverseUpperDifferent_towerMiddleBaseField n φ ha
  letI : IsScalarTower (reeIntermediateInverseNormalization n) (valuationRing n) (embeddedField n) :=
    markedInverseUpperDifferent_towerMiddleLocalField n φ ha
  letI : IsScalarTower (reeIntermediateInverseNormalization n) (baseValuationRing n) (Base n) :=
    markedInverseUpperDifferent_towerMiddleBaseFraction n φ ha
  letI : IsLocalization ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
      (markedInverseMiddleToLocal n φ ha)).primeCompl (baseValuationRing n) :=
    markedInverseMiddleToLocal_localization n φ ha
  letI : IsLocalization (Algebra.algebraMapSubmonoid (reeQuotientInverseNormalization n)
      ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
        (markedInverseMiddleToLocal n φ ha)).primeCompl) (valuationRing n) :=
    markedInverseFull_baseLocalization n φ ha
  letI : Module.IsTorsionFree (reeQuotientInverseNormalization n) (valuationRing n) := markedInverseUpperDifferent_torsionFreeFullLocal n φ ha
  have h := Ladic.differentIdeal_baseLocalization
    (A := reeIntermediateInverseNormalization n) (A' := baseValuationRing n)
    (B := reeQuotientInverseNormalization n) (B' := valuationRing n)
    (K := Base n) (L := embeddedField n)
    ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
      (markedInverseMiddleToLocal n φ ha)).primeCompl
  exact h

theorem markedInverseUpperDifferent_localization :
    (differentIdeal (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)).map
      (markedInverseFullToLocal n φ ha) =
        differentIdeal (baseValuationRing n) (valuationRing n) := by
  have h := markedInverseUpperDifferent_localization_algebraMap n φ ha
  simpa only [markedInverseFullLocalAlgebra, RingHom.algebraMap_toAlgebra] using h

theorem markedInverseUpperDifferent_localization_pow :
    (differentIdeal (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)).map
      (markedInverseFullToLocal n φ ha) =
        IsLocalRing.maximalIdeal (valuationRing n) ^ markedDifferentExponent n :=
  (markedInverseUpperDifferent_localization n φ ha).trans (markedDifferent_eq_maximalIdeal_pow n)

theorem markedInverseUpperDifferent_localization_length :
    Module.length (valuationRing n) ((valuationRing n) ⧸
      (differentIdeal (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)).map
        (markedInverseFullToLocal n φ ha)) = (markedDifferentExponent n : ℕ∞) := by
  rw [markedInverseUpperDifferent_localization_pow,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

end Ree.RationalEquationField
