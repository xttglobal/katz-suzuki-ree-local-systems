/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GaloisNormalizationFiberOrbit
public import Ree.QuotientNormalizationEquivariance
public import Ree.QuotientInverseNormalizationEquivariance
public import Ree.NormalizationBothChartsCover

/-! Every fiber of the original full Ree quotient is one matrix orbit.
All chart witnesses are constructed from the source point. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem reeOrdinaryFull_same_fiber_exists_action (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n)) (x : gluedScheme n)
    (hx : reeQuotientCurve n x = reeQuotientCurve n (reeQuotientNormalizationChart n P)) :
    ∃ g : ReeMatrixGroup n, (matrixCurveAction n g).hom (reeQuotientNormalizationChart n P) = x :=
  Ladic.normalizationChart_same_fiber_exists_action (reeQuotientCurve n)
    (reeQuotientAffineBaseChart n) (reeQuotientNormalizationChart n)
    (reeQuotientNormalizationChart_over n)
    (Ladic.normalizationChart_mem_range (reeQuotientCurve n) (reeQuotientAffineBaseChart n)
      (reeQuotientNormalizationModelIso n))
    (matrixCurveAction n) (reeQuotientNormalizationChart_equivariant n) P x hx

theorem reeInverseFull_same_fiber_exists_action (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n)) (x : gluedScheme n)
    (hx : reeQuotientCurve n x = reeQuotientCurve n (reeQuotientInverseNormalizationChart n P)) :
    ∃ g : ReeMatrixGroup n, (matrixCurveAction n g).hom (reeQuotientInverseNormalizationChart n P) = x :=
  Ladic.normalizationChart_same_fiber_exists_action (reeQuotientCurve n)
    (reeQuotientInverseAffineBaseChart n) (reeQuotientInverseNormalizationChart n)
    (reeQuotientInverseNormalizationChart_over n)
    (Ladic.normalizationChart_mem_range (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n)
      (reeQuotientInverseNormalizationModelIso n))
    (matrixCurveAction n) (reeQuotientInverseNormalizationChart_equivariant n) P x hx

theorem reeQuotientCurve_same_fiber_exists_action (n : ℕ) (x y : gluedScheme n)
    (hxy : reeQuotientCurve n y = reeQuotientCurve n x) :
    ∃ g : ReeMatrixGroup n, (matrixCurveAction n g).hom x = y := by
  rcases reeQuotientNormalizationCharts_covered n x with ⟨P, rfl⟩ | ⟨P, rfl⟩
  · exact reeOrdinaryFull_same_fiber_exists_action n P y hxy
  · exact reeInverseFull_same_fiber_exists_action n P y hxy

end Ree.RationalEquationField
