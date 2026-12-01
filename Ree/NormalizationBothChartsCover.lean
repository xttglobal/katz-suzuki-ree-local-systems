/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientNormalizationChart
public import Ree.QuotientInverseNormalizationChart
public import Ree.IntermediateNormalizationChart
public import Ree.IntermediateInverseNormalizationChart
public import Ladic.NormalizationChartCover
public import Ladic.SchemeValuativeCharts

/-! Both normalization target charts cover the original full and
intermediate curves. Every field-valued full-curve point, in particular the
marked geometric point, factors through one of the constructed normalization
charts; the target coordinate of the marked point is. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeQuotientNormalizationBaseCharts_covered (n : ℕ) (z : gluedBaseScheme n) :
    (∃ x, reeQuotientAffineBaseChart n x = z) ∨
      (∃ x, reeQuotientInverseAffineBaseChart n x = z) := by
  exact (gluedBaseScheme_covered n z).imp
    ((Ladic.iso_comp_mem_range (reeQuotientAffineBaseIso n) (affineBaseToGlued n) z).mpr)
    (fun h => (Ladic.iso_comp_mem_range (reeQuotientInverseAffineBaseIso n)
      (baseInversePolynomialChart n) z).mpr
        ((Ladic.iso_comp_mem_range (baseInversePolynomialIso n) (infinityBaseToGlued n) z).mpr h))

theorem reeQuotientNormalizationCharts_covered (n : ℕ) (z : gluedScheme n) :
    (∃ x, reeQuotientNormalizationChart n x = z) ∨
      (∃ x, reeQuotientInverseNormalizationChart n x = z) := by
  exact (reeQuotientNormalizationBaseCharts_covered n (reeQuotientCurve n z)).imp
    ((Ladic.normalizationChart_mem_range (reeQuotientCurve n)
      (reeQuotientAffineBaseChart n) (reeQuotientNormalizationModelIso n) z).mpr)
    ((Ladic.normalizationChart_mem_range (reeQuotientCurve n)
      (reeQuotientInverseAffineBaseChart n) (reeQuotientInverseNormalizationModelIso n) z).mpr)

theorem reeIntermediateNormalizationCharts_covered (n : ℕ) (z : gluedBaseScheme n) :
    (∃ x, reeIntermediateNormalizationChart n x = z) ∨
      (∃ x, reeIntermediateInverseNormalizationChart n x = z) := by
  exact (reeQuotientNormalizationBaseCharts_covered n (reeIntermediateCurve n z)).imp
    ((Ladic.normalizationChart_mem_range (reeIntermediateCurve n)
      (reeQuotientAffineBaseChart n) (reeIntermediateNormalizationModelIso n) z).mpr)
    ((Ladic.normalizationChart_mem_range (reeIntermediateCurve n)
      (reeQuotientInverseAffineBaseChart n) (reeIntermediateInverseNormalizationModelIso n) z).mpr)

theorem reeQuotientNormalization_fieldPoint_factors (n : ℕ) {K : Type} [Field K]
    (a : Spec (.of K) ⟶ gluedScheme n) :
    (∃ φ : reeQuotientNormalization n →+* K,
      Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = a) ∨
    (∃ φ : reeQuotientInverseNormalization n →+* K,
      Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = a) := by
  exact (Ladic.fieldPoint_factors_binary
    (reeQuotientNormalizationChart n) (reeQuotientInverseNormalizationChart n)
    (reeQuotientNormalizationCharts_covered n) a).imp
      (Ladic.affine_fieldPoint_factor (reeQuotientNormalizationChart n) a)
      (Ladic.affine_fieldPoint_factor (reeQuotientInverseNormalizationChart n) a)

end Ree.RationalEquationField
