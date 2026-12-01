/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedOrdinaryMiddleSchemeDifferentZero
public import Ree.MarkedInverseMiddleSchemeDifferentZero
public import Ree.NormalizationBothChartsCover
public import Ladic.SchemeStalkDifferentialLengthTowerZero

/-! The full quotient's marked scheme-stalk differential length is the
computed Borel exponent, with all chart inputs discharged. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem reeMarkedIntermediate_scheme_differential_length_zero (n : ℕ) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (gluedCoverMap n (markedPoint n)) = 0 := by
  rcases reeQuotientNormalization_fieldPoint_factors n (markedGeometricPoint n) with
    ⟨φ, ha⟩ | ⟨φ, ha⟩
  · exact reeMarkedOrdinaryMiddle_scheme_differential_length_zero n φ ha
  · exact reeMarkedInverseMiddle_scheme_differential_length_zero n φ ha

theorem reeMarkedQuotient_scheme_differential_length_eq_borel (n : ℕ) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (markedPoint n) =
      Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (markedPoint n) := by
  rw [← reeIntermediateCurve_factor n]
  exact Ladic.schemeStalkDifferentialLength_comp_of_middle_zero
    (gluedCoverMap n) (reeIntermediateCurve n) (markedPoint n)
    (reeMarkedIntermediate_scheme_differential_length_zero n)

theorem reeMarkedQuotient_scheme_differential_length (n : ℕ) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (markedPoint n) =
      (markedDifferentExponent n : ℕ∞) :=
  (reeMarkedQuotient_scheme_differential_length_eq_borel n).trans
    (markedGluedCover_differential_length n)

local instance markedSchemeFullOrd_kernelPrime (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n) :
    (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance markedSchemeFullInv_kernelPrime (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n) :
    (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ

theorem reeMarkedOrdinaryFullDifferent_native_length_eq_originalQuotientStalk (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n) :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n)
      (RingHom.ker φ) = Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (markedPoint n) :=
  (reeMarkedOrdinaryFullDifferent_native_length n φ ha).trans
    (reeMarkedQuotient_scheme_differential_length n).symm

theorem reeMarkedInverseFullDifferent_native_length_eq_originalQuotientStalk (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n) :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n)
      (reeQuotientInverseNormalization n) (RingHom.ker φ) =
        Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (markedPoint n) :=
  (reeMarkedInverseFullDifferent_native_length n φ ha).trans
    (reeMarkedQuotient_scheme_differential_length n).symm

end Ree.RationalEquationField
