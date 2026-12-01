/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedNormalizationInverseLocalCharts
public import Ladic.NormalizationGlobalFiber

/-! The constructed full and middle chart maps localize the global
normalizations at the marked closed primes. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)

theorem markedInverseMiddleToLocal_localization :
    letI := (markedInverseMiddleToLocal n φ ha).toAlgebra
    IsLocalization ((IsLocalRing.maximalIdeal (baseValuationRing n)).comap
      (markedInverseMiddleToLocal n φ ha)).primeCompl (baseValuationRing n) :=
  Ladic.localSpecOpenChartRingMap_localization (reeIntermediateInverseNormalizationChart n)
    (markedLocalBaseToGlued n) (markedInverseMiddleChart_contains_closedPoint n φ ha)

theorem markedInverseFullToLocal_localization :
    letI := (markedInverseFullToLocal n φ ha).toAlgebra
    IsLocalization ((IsLocalRing.maximalIdeal (valuationRing n)).comap
      (markedInverseFullToLocal n φ ha)).primeCompl (valuationRing n) :=
  Ladic.localSpecOpenChartRingMap_localization (reeQuotientInverseNormalizationChart n)
    (localToGlued n) (markedInverseFullChart_contains_closedPoint n φ ha)

theorem markedInverseFullToLocal_closedPoint :
    Spec.map (CommRingCat.ofHom (markedInverseFullToLocal n φ ha))
      (IsLocalRing.closedPoint (valuationRing n)) =
    Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint (LaurentTower.Constants n)) := by
  apply (reeQuotientInverseNormalizationChart n).isOpenEmbedding.injective
  have h1 := congrArg (fun f : localScheme n ⟶ gluedScheme n =>
    f (IsLocalRing.closedPoint (valuationRing n))) (markedInverseFullToLocal_fac n φ ha)
  have h2 := congrArg (fun f : constantsScheme n ⟶ gluedScheme n =>
    f (IsLocalRing.closedPoint (LaurentTower.Constants n))) ha
  exact h1.trans ((markedLocalToGlued_closedPoint n).trans
    ((markedGeometricPoint_value n _).symm.trans h2.symm))

theorem markedInverseFullToLocal_contractedMaximal :
    (IsLocalRing.maximalIdeal (valuationRing n)).comap (markedInverseFullToLocal n φ ha) =
      RingHom.ker φ :=
  congrArg PrimeSpectrum.asIdeal ((markedInverseFullToLocal_closedPoint n φ ha).trans
    (Ladic.spec_fieldPoint_eq_ker φ))

end Ree.RationalEquationField
