/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedNormalizationLocalCharts
public import Ladic.NormalizationGlobalFiber

/-! The constructed full and middle chart maps localize the global
normalizations at the marked closed primes. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (n : ℕ) (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)

theorem markedOrdinaryMiddleToLocal_localization :
    letI := (markedOrdinaryMiddleToLocal n φ ha).toAlgebra
    IsLocalization ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
      (markedOrdinaryMiddleToLocal n φ ha)).primeCompl (baseValuationRing n) :=
  Ladic.localSpecOpenChartRingMap_localization (reeIntermediateNormalizationChart n)
    (markedLocalBaseToGlued n) (markedOrdinaryMiddleChart_contains_closedPoint n φ ha)

theorem markedOrdinaryFullToLocal_localization :
    letI := (markedOrdinaryFullToLocal n φ ha).toAlgebra
    IsLocalization ((IsLocalRing.maximalIdeal (valuationRing n)).comap
      (markedOrdinaryFullToLocal n φ ha)).primeCompl (valuationRing n) :=
  Ladic.localSpecOpenChartRingMap_localization (reeQuotientNormalizationChart n)
    (localToGlued n) (markedOrdinaryFullChart_contains_closedPoint n φ ha)

theorem markedOrdinaryFullToLocal_closedPoint :
    Spec.map (CommRingCat.ofHom (markedOrdinaryFullToLocal n φ ha))
      (IsLocalRing.closedPoint (valuationRing n)) =
    Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint (LaurentTower.Constants n)) := by
  apply (reeQuotientNormalizationChart n).isOpenEmbedding.injective
  have h1 := congrArg (fun f : localScheme n ⟶ gluedScheme n =>
    f (IsLocalRing.closedPoint (valuationRing n))) (markedOrdinaryFullToLocal_fac n φ ha)
  have h2 := congrArg (fun f : constantsScheme n ⟶ gluedScheme n =>
    f (IsLocalRing.closedPoint (LaurentTower.Constants n))) ha
  exact h1.trans ((markedLocalToGlued_closedPoint n).trans
    ((markedGeometricPoint_value n _).symm.trans h2.symm))

theorem markedOrdinaryFullToLocal_contractedMaximal :
    (IsLocalRing.maximalIdeal (valuationRing n)).comap (markedOrdinaryFullToLocal n φ ha) =
      RingHom.ker φ :=
  congrArg PrimeSpectrum.asIdeal ((markedOrdinaryFullToLocal_closedPoint n φ ha).trans
    (Ladic.spec_fieldPoint_eq_ker φ))

end Ree.RationalEquationField
