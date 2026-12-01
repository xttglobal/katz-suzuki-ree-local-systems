/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ComplementaryLocalMarkedPrime
public import Ree.NormalizationTowerChart
public import Ree.InverseNormalizationTowerChart
public import Ree.RationalCoordinateCharts
public import Ladic.ClosedPointStalkLocalization
public import Ladic.SchemeLocalizationStalkMap

/-! The original ordinary and inverse middle chart rings map into the same
complementary base local ring at a common scheme point. Their original
fraction-field embeddings and contracted primes are preserved. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] complementaryLocal_baseField complementaryLocal_fractionAlgebra
  complementaryLocal_baseTower complementaryLocal_fraction complementaryLocal_fullAlgebra
  complementaryLocal_fullTower complementaryLocal_baseFullTower
local instance complementaryChart_sourceAlgebra (n : ℕ) :
    Algebra (infinityBase n) (infinityNormalization n) := infinityNormalization_algebra n
local instance complementaryChart_sourceSMul (n : ℕ) :
    SMul (infinityBase n) (infinityNormalization n) := infinityNormalization_smul n
local instance complementaryChart_sourceModule (n : ℕ) :
    Module (infinityBase n) (infinityNormalization n) := infinityNormalization_module n

def complementaryBaseLocalToGlued (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    Spec (.of (complementaryBaseLocalRing n p)) ⟶ gluedBaseScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (infinityBase n) (complementaryBaseLocalRing n p))) ≫
    infinityBaseToGlued n

theorem complementaryBaseLocalToGlued_closedPoint (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    complementaryBaseLocalToGlued n p
      (IsLocalRing.closedPoint (complementaryBaseLocalRing n p)) = infinityBaseToGlued n p := by
  have hp : Spec.map (CommRingCat.ofHom
      (algebraMap (infinityBase n) (complementaryBaseLocalRing n p)))
        (IsLocalRing.closedPoint (complementaryBaseLocalRing n p)) = p := by
    apply PrimeSpectrum.ext
    exact IsLocalization.AtPrime.under_maximalIdeal (complementaryBaseLocalRing n p) p.asIdeal
  exact congrArg (infinityBaseToGlued n) hp

theorem complementaryBaseLocalToGlued_generic (n : ℕ) (p : PrimeSpectrum (infinityBase n)) :
    Spec.map (CommRingCat.ofHom (algebraMap (complementaryBaseLocalRing n p) (Base n))) ≫
      complementaryBaseLocalToGlued n p = baseGenericPoint n := by
  rw [baseGenericPoint_infinity_chart]
  change Spec.map _ ≫ (Spec.map _ ≫ infinityBaseToGlued n) = _
  rw [← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of (infinityBase n) ⟶ CommRingCat.of (Base n) =>
    Spec.map f ≫ infinityBaseToGlued n)
  apply CommRingCat.Hom.ext
  exact (IsScalarTower.algebraMap_eq (infinityBase n) (complementaryBaseLocalRing n p) (Base n)).symm

instance complementaryBaseLocalToGlued_closedPoint_stalkIso (n : ℕ)
    (p : PrimeSpectrum (infinityBase n)) :
    IsIso ((complementaryBaseLocalToGlued n p).stalkMap
      (IsLocalRing.closedPoint (complementaryBaseLocalRing n p))) := by
  letI : IsIso ((Spec.map (CommRingCat.ofHom
      (algebraMap (infinityBase n) (complementaryBaseLocalRing n p)))).stalkMap
        (IsLocalRing.closedPoint (complementaryBaseLocalRing n p))) :=
    Ladic.localizedStalkMap_closedPoint_isIso (.of (infinityBase n))
      (.of (complementaryBaseLocalRing n p)) p.asIdeal.primeCompl
  dsimp [complementaryBaseLocalToGlued]
  rw [Scheme.Hom.stalkMap_comp]
  infer_instance

section Ordinary
variable (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientNormalization n))
  (h : reeQuotientNormalizationChart n U = infinityToGlued n P)
include h

theorem complementaryOrdinaryMiddleChart_contains_closedPoint :
    complementaryBaseLocalToGlued n (complementaryContractedBasePrime n P)
      (IsLocalRing.closedPoint (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))) ∈
        Set.range (reeIntermediateNormalizationChart n) := by
  refine ⟨reeNormalizationTowerMap n U, ?_⟩
  have ht : reeIntermediateNormalizationChart n (reeNormalizationTowerMap n U) =
      gluedCoverMap n (reeQuotientNormalizationChart n U) :=
    congrArg (fun f : Spec (.of (reeQuotientNormalization n)) ⟶ gluedBaseScheme n => f U)
      (reeNormalizationTowerChart_factor n)
  have hc : gluedCoverMap n (infinityToGlued n P) =
      infinityBaseToGlued n (complementaryContractedBasePrime n P) :=
    congrArg (fun f : infinityChart n ⟶ gluedBaseScheme n => f P) (infinityToGlued_cover n)
  exact ht.trans ((congrArg (gluedCoverMap n) h).trans
    (hc.trans (complementaryBaseLocalToGlued_closedPoint n _).symm))

def complementaryOrdinaryMiddleToLocal :
    reeIntermediateNormalization n →+* complementaryBaseLocalRing n (complementaryContractedBasePrime n P) :=
  (Ladic.localSpecOpenChartRingMap (reeIntermediateNormalizationChart n)
    (complementaryBaseLocalToGlued n (complementaryContractedBasePrime n P))
    (complementaryOrdinaryMiddleChart_contains_closedPoint n P U h)).hom

theorem complementaryOrdinaryMiddleToLocal_fac :
    Spec.map (CommRingCat.ofHom (complementaryOrdinaryMiddleToLocal n P U h)) ≫
      reeIntermediateNormalizationChart n =
        complementaryBaseLocalToGlued n (complementaryContractedBasePrime n P) :=
  Ladic.localSpecOpenChartRingMap_fac _ _ _

theorem complementaryOrdinaryMiddleToLocal_embedding :
    (algebraMap (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n)).comp
      (complementaryOrdinaryMiddleToLocal n P U h) = algebraMap (reeIntermediateNormalization n) (Base n) :=
  congrArg CommRingCat.Hom.hom (Ladic.localSpecOpenChartRingMap_generic
    (reeIntermediateNormalizationChart n)
    (complementaryBaseLocalToGlued n (complementaryContractedBasePrime n P))
    (complementaryOrdinaryMiddleChart_contains_closedPoint n P U h)
    (CommRingCat.ofHom (algebraMap (reeIntermediateNormalization n) (Base n)))
    (CommRingCat.ofHom (algebraMap (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n)))
    ((complementaryBaseLocalToGlued_generic n _).trans (reeIntermediateNormalizationChart_generic n).symm))

theorem complementaryOrdinaryMiddleToLocal_localization :
    letI := (complementaryOrdinaryMiddleToLocal n P U h).toAlgebra
    IsLocalization ((IsLocalRing.maximalIdeal
      (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))).comap
        (complementaryOrdinaryMiddleToLocal n P U h)).primeCompl
          (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) :=
  Ladic.localSpecOpenChartRingMap_localization (reeIntermediateNormalizationChart n)
    (complementaryBaseLocalToGlued n (complementaryContractedBasePrime n P))
    (complementaryOrdinaryMiddleChart_contains_closedPoint n P U h)

theorem complementaryOrdinaryMiddleToLocal_contractedMaximal :
    (IsLocalRing.maximalIdeal (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))).comap
      (complementaryOrdinaryMiddleToLocal n P U h) = U.asIdeal.under (reeIntermediateNormalization n) := by
  have hp : Spec.map (CommRingCat.ofHom (complementaryOrdinaryMiddleToLocal n P U h))
      (IsLocalRing.closedPoint (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))) =
        reeNormalizationTowerMap n U := by
    apply (reeIntermediateNormalizationChart n).isOpenEmbedding.injective
    have hf := congrArg (fun f : Spec (.of (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))) ⟶
        gluedBaseScheme n => f (IsLocalRing.closedPoint (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))))
      (complementaryOrdinaryMiddleToLocal_fac n P U h)
    have ht : reeIntermediateNormalizationChart n (reeNormalizationTowerMap n U) =
        gluedCoverMap n (reeQuotientNormalizationChart n U) :=
      congrArg (fun f : Spec (.of (reeQuotientNormalization n)) ⟶ gluedBaseScheme n => f U)
        (reeNormalizationTowerChart_factor n)
    have hc : gluedCoverMap n (infinityToGlued n P) =
        infinityBaseToGlued n (complementaryContractedBasePrime n P) :=
      congrArg (fun f : infinityChart n ⟶ gluedBaseScheme n => f P) (infinityToGlued_cover n)
    exact hf.trans ((complementaryBaseLocalToGlued_closedPoint n _).trans
      (ht.trans ((congrArg (gluedCoverMap n) h).trans hc)).symm)
  exact congrArg PrimeSpectrum.asIdeal hp

end Ordinary

section Inverse
variable (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientInverseNormalization n))
  (h : reeQuotientInverseNormalizationChart n U = infinityToGlued n P)
include h

theorem complementaryInverseMiddleChart_contains_closedPoint :
    complementaryBaseLocalToGlued n (complementaryContractedBasePrime n P)
      (IsLocalRing.closedPoint (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))) ∈
        Set.range (reeIntermediateInverseNormalizationChart n) := by
  refine ⟨reeInverseNormalizationTowerMap n U, ?_⟩
  have ht : reeIntermediateInverseNormalizationChart n (reeInverseNormalizationTowerMap n U) =
      gluedCoverMap n (reeQuotientInverseNormalizationChart n U) :=
    congrArg (fun f : Spec (.of (reeQuotientInverseNormalization n)) ⟶ gluedBaseScheme n => f U)
      (reeInverseNormalizationTowerChart_factor n)
  have hc : gluedCoverMap n (infinityToGlued n P) =
      infinityBaseToGlued n (complementaryContractedBasePrime n P) :=
    congrArg (fun f : infinityChart n ⟶ gluedBaseScheme n => f P) (infinityToGlued_cover n)
  exact ht.trans ((congrArg (gluedCoverMap n) h).trans
    (hc.trans (complementaryBaseLocalToGlued_closedPoint n _).symm))

def complementaryInverseMiddleToLocal :
    reeIntermediateInverseNormalization n →+* complementaryBaseLocalRing n (complementaryContractedBasePrime n P) :=
  (Ladic.localSpecOpenChartRingMap (reeIntermediateInverseNormalizationChart n)
    (complementaryBaseLocalToGlued n (complementaryContractedBasePrime n P))
    (complementaryInverseMiddleChart_contains_closedPoint n P U h)).hom

theorem complementaryInverseMiddleToLocal_fac :
    Spec.map (CommRingCat.ofHom (complementaryInverseMiddleToLocal n P U h)) ≫
      reeIntermediateInverseNormalizationChart n =
        complementaryBaseLocalToGlued n (complementaryContractedBasePrime n P) :=
  Ladic.localSpecOpenChartRingMap_fac _ _ _

theorem complementaryInverseMiddleToLocal_embedding :
    (algebraMap (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n)).comp
      (complementaryInverseMiddleToLocal n P U h) = algebraMap (reeIntermediateInverseNormalization n) (Base n) :=
  congrArg CommRingCat.Hom.hom (Ladic.localSpecOpenChartRingMap_generic
    (reeIntermediateInverseNormalizationChart n)
    (complementaryBaseLocalToGlued n (complementaryContractedBasePrime n P))
    (complementaryInverseMiddleChart_contains_closedPoint n P U h)
    (CommRingCat.ofHom (algebraMap (reeIntermediateInverseNormalization n) (Base n)))
    (CommRingCat.ofHom (algebraMap (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n)))
    ((complementaryBaseLocalToGlued_generic n _).trans (reeIntermediateInverseNormalizationChart_generic n).symm))

theorem complementaryInverseMiddleToLocal_localization :
    letI := (complementaryInverseMiddleToLocal n P U h).toAlgebra
    IsLocalization ((IsLocalRing.maximalIdeal
      (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))).comap
        (complementaryInverseMiddleToLocal n P U h)).primeCompl
          (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) :=
  Ladic.localSpecOpenChartRingMap_localization (reeIntermediateInverseNormalizationChart n)
    (complementaryBaseLocalToGlued n (complementaryContractedBasePrime n P))
    (complementaryInverseMiddleChart_contains_closedPoint n P U h)

theorem complementaryInverseMiddleToLocal_contractedMaximal :
    (IsLocalRing.maximalIdeal (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))).comap
      (complementaryInverseMiddleToLocal n P U h) = U.asIdeal.under (reeIntermediateInverseNormalization n) := by
  have hp : Spec.map (CommRingCat.ofHom (complementaryInverseMiddleToLocal n P U h))
      (IsLocalRing.closedPoint (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))) =
        reeInverseNormalizationTowerMap n U := by
    apply (reeIntermediateInverseNormalizationChart n).isOpenEmbedding.injective
    have hf := congrArg (fun f : Spec (.of (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))) ⟶
        gluedBaseScheme n => f (IsLocalRing.closedPoint (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))))
      (complementaryInverseMiddleToLocal_fac n P U h)
    have ht : reeIntermediateInverseNormalizationChart n (reeInverseNormalizationTowerMap n U) =
        gluedCoverMap n (reeQuotientInverseNormalizationChart n U) :=
      congrArg (fun f : Spec (.of (reeQuotientInverseNormalization n)) ⟶ gluedBaseScheme n => f U)
        (reeInverseNormalizationTowerChart_factor n)
    have hc : gluedCoverMap n (infinityToGlued n P) =
        infinityBaseToGlued n (complementaryContractedBasePrime n P) :=
      congrArg (fun f : infinityChart n ⟶ gluedBaseScheme n => f P) (infinityToGlued_cover n)
    exact hf.trans ((complementaryBaseLocalToGlued_closedPoint n _).trans
      (ht.trans ((congrArg (gluedCoverMap n) h).trans hc)).symm)
  exact congrArg PrimeSpectrum.asIdeal hp

end Inverse
end Ree.RationalEquationField
