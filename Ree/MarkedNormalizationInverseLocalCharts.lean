/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.InverseNormalizationTowerChart
public import Ree.MarkedNormalizationLocalCharts
public import Ree.RationalMarkedSchemeDifferent
public import Ree.RationalLocalGlobalMap
public import Ladic.ClosedPointStalkLocalization
public import Ladic.SchemeValuativeCharts

/-! Quotient-normalization chart ring maps into the marked DVRs. The
factorization hypothesis selects a chart; it supplies no different
exponent, local generator or completion. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)

include φ ha

theorem markedInverseFullChart_contains_closedPoint :
    localToGlued n (IsLocalRing.closedPoint (valuationRing n)) ∈
      Set.range (reeQuotientInverseNormalizationChart n) := by
  refine ⟨Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint (LaurentTower.Constants n)), ?_⟩
  exact (congrArg (fun f : constantsScheme n ⟶ gluedScheme n =>
    f (IsLocalRing.closedPoint (LaurentTower.Constants n))) ha).trans
      (markedGeometricPoint_value n _)

theorem markedInverseMiddleChart_contains_closedPoint :
    markedLocalBaseToGlued n (IsLocalRing.closedPoint (baseValuationRing n)) ∈
      Set.range (reeIntermediateInverseNormalizationChart n) := by
  let x := Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint (LaurentTower.Constants n))
  refine ⟨reeInverseNormalizationTowerMap n x, ?_⟩
  have hx : reeQuotientInverseNormalizationChart n x = markedPoint n :=
    (congrArg (fun f : constantsScheme n ⟶ gluedScheme n =>
      f (IsLocalRing.closedPoint (LaurentTower.Constants n))) ha).trans
        (markedGeometricPoint_value n _)
  have h := congrArg (fun f : Spec (.of (reeQuotientInverseNormalization n)) ⟶ gluedBaseScheme n => f x)
    (reeInverseNormalizationTowerChart_factor n)
  simpa only [Scheme.Hom.comp_apply, hx, markedGluedCover_closedPoint] using h

def markedInverseFullToLocal : reeQuotientInverseNormalization n →+* valuationRing n :=
  (Ladic.localSpecOpenChartRingMap (reeQuotientInverseNormalizationChart n) (localToGlued n)
    (markedInverseFullChart_contains_closedPoint n φ ha)).hom

def markedInverseMiddleToLocal : reeIntermediateInverseNormalization n →+* baseValuationRing n :=
  (Ladic.localSpecOpenChartRingMap (reeIntermediateInverseNormalizationChart n) (markedLocalBaseToGlued n)
    (markedInverseMiddleChart_contains_closedPoint n φ ha)).hom

theorem markedInverseFullToLocal_fac :
    Spec.map (CommRingCat.ofHom (markedInverseFullToLocal n φ ha)) ≫
      reeQuotientInverseNormalizationChart n = localToGlued n :=
  Ladic.localSpecOpenChartRingMap_fac _ _ _

theorem markedInverseMiddleToLocal_fac :
    Spec.map (CommRingCat.ofHom (markedInverseMiddleToLocal n φ ha)) ≫
      reeIntermediateInverseNormalizationChart n = markedLocalBaseToGlued n :=
  Ladic.localSpecOpenChartRingMap_fac _ _ _

theorem markedInverseFullToLocal_embedding :
    (algebraMap (valuationRing n) (embeddedField n)).comp (markedInverseFullToLocal n φ ha) =
      algebraMap (reeQuotientInverseNormalization n) (embeddedField n) :=
  congrArg CommRingCat.Hom.hom (Ladic.localSpecOpenChartRingMap_generic
    (reeQuotientInverseNormalizationChart n) (localToGlued n)
    (markedInverseFullChart_contains_closedPoint n φ ha)
    (CommRingCat.ofHom (algebraMap (reeQuotientInverseNormalization n) (embeddedField n)))
    (CommRingCat.ofHom (algebraMap (valuationRing n) (embeddedField n)))
    ((localToGlued_generic n).trans (reeQuotientInverseNormalizationChart_generic n).symm))

theorem markedInverseMiddleToLocal_embedding :
    (algebraMap (baseValuationRing n) (Base n)).comp (markedInverseMiddleToLocal n φ ha) =
      algebraMap (reeIntermediateInverseNormalization n) (Base n) :=
  congrArg CommRingCat.Hom.hom (Ladic.localSpecOpenChartRingMap_generic
    (reeIntermediateInverseNormalizationChart n) (markedLocalBaseToGlued n)
    (markedInverseMiddleChart_contains_closedPoint n φ ha)
    (CommRingCat.ofHom (algebraMap (reeIntermediateInverseNormalization n) (Base n)))
    (CommRingCat.ofHom (algebraMap (baseValuationRing n) (Base n)))
    ((markedLocalBaseToGlued_generic n).trans (reeIntermediateInverseNormalizationChart_generic n).symm))

theorem markedInverseLocalCharts_ring_square :
    (markedInverseFullToLocal n φ ha).comp (reeIntermediateInverseNormalizationToFull n).toRingHom =
      (localBaseMap n).comp (markedInverseMiddleToLocal n φ ha) := by
  apply Ladic.ring_compatibility_of_spec_square
  change Spec.map (CommRingCat.ofHom (markedInverseFullToLocal n φ ha)) ≫
    reeInverseNormalizationTowerMap n = localCover n ≫
      Spec.map (CommRingCat.ofHom (markedInverseMiddleToLocal n φ ha))
  apply (cancel_mono (reeIntermediateInverseNormalizationChart n)).mp
  calc
    _ = Spec.map (CommRingCat.ofHom (markedInverseFullToLocal n φ ha)) ≫
        (reeInverseNormalizationTowerMap n ≫ reeIntermediateInverseNormalizationChart n) :=
      Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom (markedInverseFullToLocal n φ ha)) ≫
        (reeQuotientInverseNormalizationChart n ≫ gluedCoverMap n) :=
      congrArg (fun f => Spec.map (CommRingCat.ofHom (markedInverseFullToLocal n φ ha)) ≫ f)
        (reeInverseNormalizationTowerChart_factor n)
    _ = (Spec.map (CommRingCat.ofHom (markedInverseFullToLocal n φ ha)) ≫
        reeQuotientInverseNormalizationChart n) ≫ gluedCoverMap n := (Category.assoc _ _ _).symm
    _ = localToGlued n ≫ gluedCoverMap n :=
      congrArg (fun f => f ≫ gluedCoverMap n) (markedInverseFullToLocal_fac n φ ha)
    _ = localCover n ≫ markedLocalBaseToGlued n := markedLocalToGlued_cover n
    _ = localCover n ≫ (Spec.map (CommRingCat.ofHom (markedInverseMiddleToLocal n φ ha)) ≫
        reeIntermediateInverseNormalizationChart n) :=
      congrArg (fun f => localCover n ≫ f) (markedInverseMiddleToLocal_fac n φ ha).symm
    _ = _ := (Category.assoc _ _ _).symm

end Ree.RationalEquationField
