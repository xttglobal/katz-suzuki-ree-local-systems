/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.NormalizationTowerChart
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

def markedLocalBaseToGlued (n : ℕ) : localBaseScheme n ⟶ gluedBaseScheme n :=
  localBaseToAffine n ≫ affineBaseToGlued n

theorem markedLocalToGlued_closedPoint (n : ℕ) :
    localToGlued n (IsLocalRing.closedPoint (valuationRing n)) = markedPoint n := rfl

theorem markedLocalToGlued_cover (n : ℕ) :
    localToGlued n ≫ gluedCoverMap n = localCover n ≫ markedLocalBaseToGlued n := by
  dsimp [localToGlued, markedLocalBaseToGlued]
  rw [Category.assoc, affineToGlued_cover, ← Category.assoc,
    (affineCoverMap_localization n).w, Category.assoc]

theorem markedGluedCover_closedPoint (n : ℕ) :
    gluedCoverMap n (markedPoint n) =
      markedLocalBaseToGlued n (IsLocalRing.closedPoint (baseValuationRing n)) := by
  have h := congrArg (fun f : localScheme n ⟶ gluedBaseScheme n =>
    f (IsLocalRing.closedPoint (valuationRing n))) (markedLocalToGlued_cover n)
  simpa only [Scheme.Hom.comp_apply, markedLocalToGlued_closedPoint,
    localCover_marked_closedPoint] using h

theorem markedLocalBaseToGlued_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom (algebraMap (baseValuationRing n) (Base n))) ≫
      markedLocalBaseToGlued n = baseGenericPoint n := by
  rw [baseGenericPoint_chart]
  change Spec.map _ ≫ (Spec.map _ ≫ affineBaseToGlued n) = _
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1

instance markedLocalToGlued_closedPoint_stalkIso (n : ℕ) :
    IsIso ((localToGlued n).stalkMap (IsLocalRing.closedPoint (valuationRing n))) := by
  dsimp [localToGlued]
  rw [Scheme.Hom.stalkMap_comp]
  infer_instance

instance markedLocalBaseToGlued_closedPoint_stalkIso (n : ℕ) :
    IsIso ((markedLocalBaseToGlued n).stalkMap
      (IsLocalRing.closedPoint (baseValuationRing n))) := by
  dsimp [markedLocalBaseToGlued]
  rw [Scheme.Hom.stalkMap_comp]
  infer_instance

variable (n : ℕ) (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)

include φ ha

theorem markedOrdinaryFullChart_contains_closedPoint :
    localToGlued n (IsLocalRing.closedPoint (valuationRing n)) ∈
      Set.range (reeQuotientNormalizationChart n) := by
  refine ⟨Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint (LaurentTower.Constants n)), ?_⟩
  exact (congrArg (fun f : constantsScheme n ⟶ gluedScheme n =>
    f (IsLocalRing.closedPoint (LaurentTower.Constants n))) ha).trans
      (markedGeometricPoint_value n _)

theorem markedOrdinaryMiddleChart_contains_closedPoint :
    markedLocalBaseToGlued n (IsLocalRing.closedPoint (baseValuationRing n)) ∈
      Set.range (reeIntermediateNormalizationChart n) := by
  let x := Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint (LaurentTower.Constants n))
  refine ⟨reeNormalizationTowerMap n x, ?_⟩
  have hx : reeQuotientNormalizationChart n x = markedPoint n :=
    (congrArg (fun f : constantsScheme n ⟶ gluedScheme n =>
      f (IsLocalRing.closedPoint (LaurentTower.Constants n))) ha).trans
        (markedGeometricPoint_value n _)
  have h := congrArg (fun f : Spec (.of (reeQuotientNormalization n)) ⟶ gluedBaseScheme n => f x)
    (reeNormalizationTowerChart_factor n)
  simpa only [Scheme.Hom.comp_apply, hx, markedGluedCover_closedPoint] using h

def markedOrdinaryFullToLocal : reeQuotientNormalization n →+* valuationRing n :=
  (Ladic.localSpecOpenChartRingMap (reeQuotientNormalizationChart n) (localToGlued n)
    (markedOrdinaryFullChart_contains_closedPoint n φ ha)).hom

def markedOrdinaryMiddleToLocal : reeIntermediateNormalization n →+* baseValuationRing n :=
  (Ladic.localSpecOpenChartRingMap (reeIntermediateNormalizationChart n) (markedLocalBaseToGlued n)
    (markedOrdinaryMiddleChart_contains_closedPoint n φ ha)).hom

theorem markedOrdinaryFullToLocal_fac :
    Spec.map (CommRingCat.ofHom (markedOrdinaryFullToLocal n φ ha)) ≫
      reeQuotientNormalizationChart n = localToGlued n :=
  Ladic.localSpecOpenChartRingMap_fac _ _ _

theorem markedOrdinaryMiddleToLocal_fac :
    Spec.map (CommRingCat.ofHom (markedOrdinaryMiddleToLocal n φ ha)) ≫
      reeIntermediateNormalizationChart n = markedLocalBaseToGlued n :=
  Ladic.localSpecOpenChartRingMap_fac _ _ _

theorem markedOrdinaryFullToLocal_embedding :
    (algebraMap (valuationRing n) (embeddedField n)).comp (markedOrdinaryFullToLocal n φ ha) =
      algebraMap (reeQuotientNormalization n) (embeddedField n) :=
  congrArg CommRingCat.Hom.hom (Ladic.localSpecOpenChartRingMap_generic
    (reeQuotientNormalizationChart n) (localToGlued n)
    (markedOrdinaryFullChart_contains_closedPoint n φ ha)
    (CommRingCat.ofHom (algebraMap (reeQuotientNormalization n) (embeddedField n)))
    (CommRingCat.ofHom (algebraMap (valuationRing n) (embeddedField n)))
    ((localToGlued_generic n).trans (reeQuotientNormalizationChart_generic n).symm))

theorem markedOrdinaryMiddleToLocal_embedding :
    (algebraMap (baseValuationRing n) (Base n)).comp (markedOrdinaryMiddleToLocal n φ ha) =
      algebraMap (reeIntermediateNormalization n) (Base n) :=
  congrArg CommRingCat.Hom.hom (Ladic.localSpecOpenChartRingMap_generic
    (reeIntermediateNormalizationChart n) (markedLocalBaseToGlued n)
    (markedOrdinaryMiddleChart_contains_closedPoint n φ ha)
    (CommRingCat.ofHom (algebraMap (reeIntermediateNormalization n) (Base n)))
    (CommRingCat.ofHom (algebraMap (baseValuationRing n) (Base n)))
    ((markedLocalBaseToGlued_generic n).trans (reeIntermediateNormalizationChart_generic n).symm))

theorem markedOrdinaryLocalCharts_ring_square :
    (markedOrdinaryFullToLocal n φ ha).comp (reeIntermediateNormalizationToFull n).toRingHom =
      (localBaseMap n).comp (markedOrdinaryMiddleToLocal n φ ha) := by
  apply Ladic.ring_compatibility_of_spec_square
  change Spec.map (CommRingCat.ofHom (markedOrdinaryFullToLocal n φ ha)) ≫
    reeNormalizationTowerMap n = localCover n ≫
      Spec.map (CommRingCat.ofHom (markedOrdinaryMiddleToLocal n φ ha))
  apply (cancel_mono (reeIntermediateNormalizationChart n)).mp
  calc
    _ = Spec.map (CommRingCat.ofHom (markedOrdinaryFullToLocal n φ ha)) ≫
        (reeNormalizationTowerMap n ≫ reeIntermediateNormalizationChart n) :=
      Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom (markedOrdinaryFullToLocal n φ ha)) ≫
        (reeQuotientNormalizationChart n ≫ gluedCoverMap n) :=
      congrArg (fun f => Spec.map (CommRingCat.ofHom (markedOrdinaryFullToLocal n φ ha)) ≫ f)
        (reeNormalizationTowerChart_factor n)
    _ = (Spec.map (CommRingCat.ofHom (markedOrdinaryFullToLocal n φ ha)) ≫
        reeQuotientNormalizationChart n) ≫ gluedCoverMap n := (Category.assoc _ _ _).symm
    _ = localToGlued n ≫ gluedCoverMap n :=
      congrArg (fun f => f ≫ gluedCoverMap n) (markedOrdinaryFullToLocal_fac n φ ha)
    _ = localCover n ≫ markedLocalBaseToGlued n := markedLocalToGlued_cover n
    _ = localCover n ≫ (Spec.map (CommRingCat.ofHom (markedOrdinaryMiddleToLocal n φ ha)) ≫
        reeIntermediateNormalizationChart n) :=
      congrArg (fun f => localCover n ≫ f) (markedOrdinaryMiddleToLocal_fac n φ ha).symm
    _ = _ := (Category.assoc _ _ _).symm

end Ree.RationalEquationField
