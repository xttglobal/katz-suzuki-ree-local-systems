/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedNormalizationInverseChartLocalization
public import Ladic.IntegralClosureLocalization

/-! Simultaneous localization of the finite full-over-middle normalization
in the marked valuation rings, using the constructed chart maps. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance markedInverseBaseLocalization_fieldAlgebra (n : ℕ) :
    Algebra (Base n) (embeddedField n) := (embeddedField n).toSubalgebra.algebra

variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n =
    markedGeometricPoint n)

abbrev markedInverseMiddleLocalAlgebra :
    Algebra (reeIntermediateInverseNormalization n) (baseValuationRing n) :=
  (markedInverseMiddleToLocal n φ ha).toAlgebra

abbrev markedInverseFullLocalAlgebra :
    Algebra (reeQuotientInverseNormalization n) (valuationRing n) :=
  (markedInverseFullToLocal n φ ha).toAlgebra

abbrev markedInverseMiddleFullLocalAlgebra :
    Algebra (reeIntermediateInverseNormalization n) (valuationRing n) :=
  ((localBaseMap n).comp (markedInverseMiddleToLocal n φ ha)).toAlgebra

theorem markedInverseMiddleToLocal_equation_embedding :
    (algebraMap (baseValuationRing n) (embeddedField n)).comp
      (markedInverseMiddleToLocal n φ ha) =
        algebraMap (reeIntermediateInverseNormalization n) (embeddedField n) := by
  calc
    _ = ((algebraMap (Base n) (embeddedField n)).comp
        (algebraMap (baseValuationRing n) (Base n))).comp
          (markedInverseMiddleToLocal n φ ha) :=
      congrArg (fun f : baseValuationRing n →+* embeddedField n =>
        f.comp (markedInverseMiddleToLocal n φ ha))
        (IsScalarTower.algebraMap_eq (baseValuationRing n) (Base n) (embeddedField n))
    _ = (algebraMap (Base n) (embeddedField n)).comp
        ((algebraMap (baseValuationRing n) (Base n)).comp (markedInverseMiddleToLocal n φ ha)) :=
      RingHom.comp_assoc _ _ _
    _ = (algebraMap (Base n) (embeddedField n)).comp
        (algebraMap (reeIntermediateInverseNormalization n) (Base n)) :=
      congrArg (fun f : reeIntermediateInverseNormalization n →+* Base n =>
        (algebraMap (Base n) (embeddedField n)).comp f)
        (markedInverseMiddleToLocal_embedding n φ ha)
    _ = _ := (IsScalarTower.algebraMap_eq (reeIntermediateInverseNormalization n) (Base n)
      (embeddedField n)).symm

theorem markedInverseMiddleFullToLocal_embedding :
    (algebraMap (valuationRing n) (embeddedField n)).comp
      ((localBaseMap n).comp (markedInverseMiddleToLocal n φ ha)) =
        algebraMap (reeIntermediateInverseNormalization n) (embeddedField n) := by
  calc
    _ = ((algebraMap (valuationRing n) (embeddedField n)).comp (localBaseMap n)).comp
        (markedInverseMiddleToLocal n φ ha) := (RingHom.comp_assoc _ _ _).symm
    _ = (algebraMap (baseValuationRing n) (embeddedField n)).comp
        (markedInverseMiddleToLocal n φ ha) := rfl
    _ = _ := markedInverseMiddleToLocal_equation_embedding n φ ha

theorem markedInverseFull_baseLocalization :
    letI := markedInverseMiddleLocalAlgebra n φ ha
    letI := markedInverseFullLocalAlgebra n φ ha
    letI := markedInverseMiddleFullLocalAlgebra n φ ha
    IsLocalization (Algebra.algebraMapSubmonoid (reeQuotientInverseNormalization n)
      ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
        (markedInverseMiddleToLocal n φ ha)).primeCompl) (valuationRing n) := by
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
    IsScalarTower.of_algebraMap_eq' (markedInverseLocalCharts_ring_square n φ ha).symm
  letI : IsScalarTower (reeQuotientInverseNormalization n) (valuationRing n) (embeddedField n) :=
    IsScalarTower.of_algebraMap_eq' (markedInverseFullToLocal_embedding n φ ha).symm
  letI : IsScalarTower (reeIntermediateInverseNormalization n) (baseValuationRing n) (embeddedField n) :=
    IsScalarTower.of_algebraMap_eq' (markedInverseMiddleToLocal_equation_embedding n φ ha).symm
  letI : IsScalarTower (reeIntermediateInverseNormalization n) (valuationRing n) (embeddedField n) :=
    IsScalarTower.of_algebraMap_eq' (markedInverseMiddleFullToLocal_embedding n φ ha).symm
  letI : IsLocalization ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
      (markedInverseMiddleToLocal n φ ha)).primeCompl (baseValuationRing n) :=
    markedInverseMiddleToLocal_localization n φ ha
  exact Ladic.integralClosure_localization (reeIntermediateInverseNormalization n)
    (baseValuationRing n) (reeQuotientInverseNormalization n) (valuationRing n) (embeddedField n)
    ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
      (markedInverseMiddleToLocal n φ ha)).primeCompl

end Ree.RationalEquationField
