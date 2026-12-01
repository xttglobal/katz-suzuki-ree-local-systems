/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedNormalizationChartLocalization
public import Ladic.IntegralClosureLocalization

/-! Simultaneous localization of the finite full-over-middle normalization
in the marked valuation rings, using the constructed chart maps. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance markedBaseLocalization_fieldAlgebra (n : ℕ) :
    Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra

variable (n : ℕ) (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
  (ha : AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n =
    markedGeometricPoint n)

abbrev markedOrdinaryMiddleLocalAlgebra :
    Algebra (reeIntermediateNormalization n) (baseValuationRing n) :=
  (markedOrdinaryMiddleToLocal n φ ha).toAlgebra

abbrev markedOrdinaryFullLocalAlgebra :
    Algebra (reeQuotientNormalization n) (valuationRing n) :=
  (markedOrdinaryFullToLocal n φ ha).toAlgebra

abbrev markedOrdinaryMiddleFullLocalAlgebra :
    Algebra (reeIntermediateNormalization n) (valuationRing n) :=
  ((localBaseMap n).comp (markedOrdinaryMiddleToLocal n φ ha)).toAlgebra

theorem markedOrdinaryMiddleToLocal_equation_embedding :
    (algebraMap (baseValuationRing n) (embeddedField n)).comp
      (markedOrdinaryMiddleToLocal n φ ha) =
        algebraMap (reeIntermediateNormalization n) (embeddedField n) := by
  calc
    _ = ((algebraMap (Base n) (embeddedField n)).comp
        (algebraMap (baseValuationRing n) (Base n))).comp
          (markedOrdinaryMiddleToLocal n φ ha) :=
      congrArg (fun f : baseValuationRing n →+* embeddedField n =>
        f.comp (markedOrdinaryMiddleToLocal n φ ha))
        (IsScalarTower.algebraMap_eq (baseValuationRing n) (Base n) (embeddedField n))
    _ = (algebraMap (Base n) (embeddedField n)).comp
        ((algebraMap (baseValuationRing n) (Base n)).comp (markedOrdinaryMiddleToLocal n φ ha)) :=
      RingHom.comp_assoc _ _ _
    _ = (algebraMap (Base n) (embeddedField n)).comp
        (algebraMap (reeIntermediateNormalization n) (Base n)) :=
      congrArg (fun f : reeIntermediateNormalization n →+* Base n =>
        (algebraMap (Base n) (embeddedField n)).comp f)
        (markedOrdinaryMiddleToLocal_embedding n φ ha)
    _ = _ := (IsScalarTower.algebraMap_eq (reeIntermediateNormalization n) (Base n)
      (embeddedField n)).symm

theorem markedOrdinaryMiddleFullToLocal_embedding :
    (algebraMap (valuationRing n) (embeddedField n)).comp
      ((localBaseMap n).comp (markedOrdinaryMiddleToLocal n φ ha)) =
        algebraMap (reeIntermediateNormalization n) (embeddedField n) := by
  calc
    _ = ((algebraMap (valuationRing n) (embeddedField n)).comp (localBaseMap n)).comp
        (markedOrdinaryMiddleToLocal n φ ha) := (RingHom.comp_assoc _ _ _).symm
    _ = (algebraMap (baseValuationRing n) (embeddedField n)).comp
        (markedOrdinaryMiddleToLocal n φ ha) := rfl
    _ = _ := markedOrdinaryMiddleToLocal_equation_embedding n φ ha

theorem markedOrdinaryFull_baseLocalization :
    letI := markedOrdinaryMiddleLocalAlgebra n φ ha
    letI := markedOrdinaryFullLocalAlgebra n φ ha
    letI := markedOrdinaryMiddleFullLocalAlgebra n φ ha
    IsLocalization (Algebra.algebraMapSubmonoid (reeQuotientNormalization n)
      ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
        (markedOrdinaryMiddleToLocal n φ ha)).primeCompl) (valuationRing n) := by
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
  letI : IsLocalization ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
      (markedOrdinaryMiddleToLocal n φ ha)).primeCompl (baseValuationRing n) :=
    markedOrdinaryMiddleToLocal_localization n φ ha
  exact Ladic.integralClosure_localization (reeIntermediateNormalization n)
    (baseValuationRing n) (reeQuotientNormalization n) (valuationRing n) (embeddedField n)
    ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
      (markedOrdinaryMiddleToLocal n φ ha)).primeCompl

end Ree.RationalEquationField
