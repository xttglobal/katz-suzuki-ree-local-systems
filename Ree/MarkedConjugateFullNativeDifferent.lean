/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LocalizedIdealLengthEquivariance
public import Ree.MarkedOrdinaryFullNativeDifferent
public import Ree.MarkedInverseFullNativeDifferent
public import Ree.MarkedOrbitFullSchemeDifferent

/-! The full-group different length is constant on the marked quotient
fiber and agrees with the original full scheme length at every acted-on
marked point, on both normalization charts. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance (n : ℕ) : Algebra.IsSeparable (reeInvariantField n) (embeddedField n) :=
  (reeInvariantField_galois n).to_isSeparable

section Ordinary
variable (n : ℕ) (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)
local instance : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance (g : ReeMatrixGroup n) : (g⁻¹ • RingHom.ker φ).IsPrime :=
  Ideal.IsPrime.smul g⁻¹

include ha in
theorem reeMarkedOrdinaryFullFiber_native_different_length
    (P : Ideal (reeQuotientNormalization n)) [P.IsPrime]
    (hP : P.under (reeQuotientPolynomialRing n) = (RingHom.ker φ).under (reeQuotientPolynomialRing n)) :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) P =
      (markedDifferentExponent n : ℕ∞) :=
  (Ladic.localizedDifferentLength_galois_fiber
    (K := reeInvariantField n) (L := embeddedField n) P (RingHom.ker φ) hP).trans
      (reeMarkedOrdinaryFullDifferent_native_length n φ ha)

include ha in
theorem reeMarkedOrdinaryConjugate_full_native_different_length (g : ReeMatrixGroup n) :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n)
      (g⁻¹ • RingHom.ker φ) = (markedDifferentExponent n : ℕ∞) :=
  reeMarkedOrdinaryFullFiber_native_different_length n φ ha _
    ((RingHom.ker φ).under_smul (reeQuotientPolynomialRing n) g⁻¹)

include ha in
theorem reeMarkedOrdinaryConjugate_full_native_eq_original_scheme (g : ReeMatrixGroup n) :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n)
      (g⁻¹ • RingHom.ker φ) =
        Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)
          ((matrixCurveAction n g⁻¹).hom (markedPoint n)) :=
  (reeMarkedOrdinaryConjugate_full_native_different_length n φ ha g).trans
    (reeMarkedOrbit_full_scheme_differential_length n _ ⟨g⁻¹, rfl⟩).symm
end Ordinary

section Inverse
variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)
local instance : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance (g : ReeMatrixGroup n) : (g⁻¹ • RingHom.ker φ).IsPrime :=
  Ideal.IsPrime.smul g⁻¹

include ha in
theorem reeMarkedInverseFullFiber_native_different_length
    (P : Ideal (reeQuotientInverseNormalization n)) [P.IsPrime]
    (hP : P.under (reeQuotientInversePolynomialRing n) = (RingHom.ker φ).under (reeQuotientInversePolynomialRing n)) :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) P =
      (markedDifferentExponent n : ℕ∞) :=
  (Ladic.localizedDifferentLength_galois_fiber
    (K := reeInvariantField n) (L := embeddedField n) P (RingHom.ker φ) hP).trans
      (reeMarkedInverseFullDifferent_native_length n φ ha)

include ha in
theorem reeMarkedInverseConjugate_full_native_different_length (g : ReeMatrixGroup n) :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)
      (g⁻¹ • RingHom.ker φ) = (markedDifferentExponent n : ℕ∞) :=
  reeMarkedInverseFullFiber_native_different_length n φ ha _
    ((RingHom.ker φ).under_smul (reeQuotientInversePolynomialRing n) g⁻¹)

include ha in
theorem reeMarkedInverseConjugate_full_native_eq_original_scheme (g : ReeMatrixGroup n) :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)
      (g⁻¹ • RingHom.ker φ) =
        Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)
          ((matrixCurveAction n g⁻¹).hom (markedPoint n)) :=
  (reeMarkedInverseConjugate_full_native_different_length n φ ha g).trans
    (reeMarkedOrbit_full_scheme_differential_length n _ ⟨g⁻¹, rfl⟩).symm
end Inverse

end Ree.RationalEquationField
