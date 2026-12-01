/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateNativeDifferentStalkIdeal
public import Ladic.DvrIdealQuotientLength
public import Ree.NormalizationBothChartsCover
public import Ree.IntermediateGlobalNativeDifferentLength

/-! Intrinsic ideal quotients in the original scheme stalks have the
different lengths already established on the normalization charts. This is a
compatible family of stalk ideals, not yet an IdealSheafData or Cartier
divisor construction. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def reeIntermediateDifferentialStalkIdeal (n : ℕ) (z : gluedBaseScheme n) :
    Ideal ((gluedBaseScheme n).presheaf.stalk z) :=
  Ladic.schemeStalkKaehlerAnnihilator (reeIntermediateCurve n) z

def reeIntermediateDifferentialStalkIdealLength (n : ℕ) (z : gluedBaseScheme n) : ℕ∞ :=
  Ladic.schemeStalkKaehlerAnnihilatorLength (reeIntermediateCurve n) z

theorem reeIntermediateDifferentialStalkIdealLength_eq_native (n : ℕ) (z : gluedBaseScheme n) :
    reeIntermediateDifferentialStalkIdealLength n z =
      reeIntermediateNativeDifferentLength n z := by
  rcases reeIntermediateNormalizationCharts_covered n z with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · exact (Ladic.schemeChartStalkIdealLength_eq_native (reeQuotientPolynomialRing n) (reeIntermediateNormalization n)
      (reeIntermediateCurve n) (reeIntermediateNormalizationChart n) Q
      (reeIntermediateNormalization_stalk_different_comap n Q)).trans
        (reeIntermediateNativeDifferentLength_ordinary n Q).symm
  · exact (Ladic.schemeChartStalkIdealLength_eq_native (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n)
      (reeIntermediateCurve n) (reeIntermediateInverseNormalizationChart n) Q
      (reeIntermediateInverseNormalization_stalk_different_comap n Q)).trans
        (reeIntermediateNativeDifferentLength_inverse n Q).symm

theorem reeIntermediateDifferentialStalkIdealLength_finite (n : ℕ) (c : LaurentTower.Constants n) :
    reeIntermediateDifferentialStalkIdealLength n
      (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) =
        ((reeIntermediateWronskian n).rootMultiplicity c : ℕ∞) :=
  (reeIntermediateDifferentialStalkIdealLength_eq_native n _).trans
    (reeIntermediateNativeDifferentLength_finite n c)

theorem reeIntermediateDifferentialStalkIdealLength_infinity (n : ℕ) :
    reeIntermediateDifferentialStalkIdealLength n
      (baseCoordinateChart n true ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩) =
        (reeIntermediateInfinityOrder n : ℕ∞) :=
  (reeIntermediateDifferentialStalkIdealLength_eq_native n _).trans
    (reeIntermediateNativeDifferentLength_infinity n)

theorem reeIntermediateDifferentialStalkIdealLength_zero_off_support (n : ℕ)
    (c : LaurentTower.Constants n) (hc : c ∉ (reeIntermediateWronskian n).roots.toFinset) :
    reeIntermediateDifferentialStalkIdealLength n
      (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) = 0 :=
  (reeIntermediateDifferentialStalkIdealLength_eq_native n _).trans
    (reeIntermediateNativeDifferentLength_zero_off_support n c hc)

theorem reeIntermediateDifferentialStalkIdealLength_total (n : ℕ) :
    (∑ c ∈ (reeIntermediateWronskian n).roots.toFinset,
      reeIntermediateDifferentialStalkIdealLength n
        (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩)) +
      reeIntermediateDifferentialStalkIdealLength n
        (baseCoordinateChart n true
          ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩) =
      (2*q n^3 : ℕ) := by
  simp only [reeIntermediateDifferentialStalkIdealLength_eq_native]
  exact reeIntermediateNativeDifferentLength_total n

end Ree.RationalEquationField
