/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ComplementaryOrdinaryNormalizationDifferent
public import Ree.ComplementaryInverseNormalizationDifferent
public import Ree.MarkedOrdinaryConjugateSchemeRamification
public import Ree.MarkedInverseConjugateSchemeRamification
public import Ree.MarkedConjugateFullNativeDifferent

/-! Upper different lengths at every other marked point, including the
original ordinary/inverse conjugate primes. Local model, chart and prime
witnesses are discharged. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

attribute [local instance] complementaryLocal_baseField complementaryLocal_fractionAlgebra
  complementaryLocal_baseTower complementaryLocal_fraction complementaryLocal_fullAlgebra
  complementaryLocal_fullTower complementaryLocal_baseFullTower
  complementaryLocal_normalizationRing complementaryLocal_normalizationBaseAlgebra
  complementaryLocal_normalizationBaseSMul complementaryLocal_normalizationBaseModule
  complementaryLocal_normalizationBaseTower
attribute [local instance] complementaryChart_sourceAlgebra complementaryChart_sourceSMul
  complementaryChart_sourceModule

theorem reeMarkedConjugate_other_point (n : ℕ) (g : ReeMatrixGroup n)
    (hg : (g : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    (matrixCurveAction n g⁻¹).hom (markedPoint n) ≠ markedPoint n := by
  intro he
  apply hg
  apply QuotientGroup.eq.mpr
  simpa only [mul_one] using (matrixCurveAction_fixes_markedPoint_iff n g⁻¹).mp he

theorem reeOtherMarkedOrdinary_native_upper_length (n : ℕ) (U : PrimeSpectrum (reeQuotientNormalization n))
    (hx : reeQuotientNormalizationChart n U ∈ reeMarkedOrbit n)
    (hne : reeQuotientNormalizationChart n U ≠ markedPoint n) :
    Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n) U.asIdeal = (q n - 2 : ℕ) :=
  (reeOtherMarkedPoint_infinity_zero n (reeQuotientNormalizationChart n U) hx hne).elim
    (fun P hP => (complementaryOrdinary_native_different_length_eq_original_scheme n P U hP.1.symm).trans
      (reeOtherMarked_upper_scheme_differential_length n (reeQuotientNormalizationChart n U) hx hne))

section Ordinary
variable (n : ℕ) (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)
local instance : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance (g : ReeMatrixGroup n) : (g⁻¹ • RingHom.ker φ).IsPrime := Ideal.IsPrime.smul g⁻¹
include ha

theorem reeMarkedOrdinaryConjugate_chart_point (g : ReeMatrixGroup n) :
    reeQuotientNormalizationChart n
      (⟨g⁻¹ • RingHom.ker φ, inferInstance⟩ : PrimeSpectrum (reeQuotientNormalization n)) =
        (matrixCurveAction n g⁻¹).hom (markedPoint n) := by
  have hx := (Ladic.normalizationChart_kernelPoint_value (reeQuotientNormalizationChart n)
    φ (markedGeometricPoint n) ha).trans (markedGeometricPoint_value n _)
  exact (Ladic.normalizationChart_smul_point (reeQuotientNormalizationChart n)
    g⁻¹ (matrixCurveAction n g⁻¹).hom (reeQuotientNormalizationChart_equivariant n g⁻¹)
    (⟨RingHom.ker φ, inferInstance⟩ : PrimeSpectrum (reeQuotientNormalization n))).trans
      (congrArg (fun x => (matrixCurveAction n g⁻¹).hom x) hx)

theorem reeMarkedOrdinaryConjugate_other_native_upper_length (g : ReeMatrixGroup n)
    (hg : (g : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n)
      (g⁻¹ • RingHom.ker φ) = (q n - 2 : ℕ) := by
  let U : PrimeSpectrum (reeQuotientNormalization n) := ⟨g⁻¹ • RingHom.ker φ, inferInstance⟩
  have hp : reeQuotientNormalizationChart n U = (matrixCurveAction n g⁻¹).hom (markedPoint n) :=
    reeMarkedOrdinaryConjugate_chart_point n φ ha g
  have hx : reeQuotientNormalizationChart n U ∈ reeMarkedOrbit n := ⟨g⁻¹, hp.symm⟩
  have hne : reeQuotientNormalizationChart n U ≠ markedPoint n :=
    fun he => reeMarkedConjugate_other_point n g hg (hp.symm.trans he)
  exact reeOtherMarkedOrdinary_native_upper_length n U hx hne

theorem reeMarkedOrdinaryConjugate_other_native_upper_eq_original_scheme (g : ReeMatrixGroup n)
    (hg : (g : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n)
      (g⁻¹ • RingHom.ker φ) =
        Ladic.schemeStalkDifferentialLength (gluedCoverMap n)
          ((matrixCurveAction n g⁻¹).hom (markedPoint n)) :=
  (reeMarkedOrdinaryConjugate_other_native_upper_length n φ ha g hg).trans
    (reeOtherMarked_upper_scheme_differential_length n _ ⟨g⁻¹, rfl⟩
      (reeMarkedConjugate_other_point n g hg)).symm
end Ordinary

theorem reeOtherMarkedInverse_native_upper_length (n : ℕ) (U : PrimeSpectrum (reeQuotientInverseNormalization n))
    (hx : reeQuotientInverseNormalizationChart n U ∈ reeMarkedOrbit n)
    (hne : reeQuotientInverseNormalizationChart n U ≠ markedPoint n) :
    Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) U.asIdeal = (q n - 2 : ℕ) :=
  (reeOtherMarkedPoint_infinity_zero n (reeQuotientInverseNormalizationChart n U) hx hne).elim
    (fun P hP => (complementaryInverse_native_different_length_eq_original_scheme n P U hP.1.symm).trans
      (reeOtherMarked_upper_scheme_differential_length n (reeQuotientInverseNormalizationChart n U) hx hne))

section Inverse
variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)
local instance : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance (g : ReeMatrixGroup n) : (g⁻¹ • RingHom.ker φ).IsPrime := Ideal.IsPrime.smul g⁻¹
include ha

theorem reeMarkedInverseConjugate_chart_point (g : ReeMatrixGroup n) :
    reeQuotientInverseNormalizationChart n
      (⟨g⁻¹ • RingHom.ker φ, inferInstance⟩ : PrimeSpectrum (reeQuotientInverseNormalization n)) =
        (matrixCurveAction n g⁻¹).hom (markedPoint n) := by
  have hx := (Ladic.normalizationChart_kernelPoint_value (reeQuotientInverseNormalizationChart n)
    φ (markedGeometricPoint n) ha).trans (markedGeometricPoint_value n _)
  exact (Ladic.normalizationChart_smul_point (reeQuotientInverseNormalizationChart n)
    g⁻¹ (matrixCurveAction n g⁻¹).hom (reeQuotientInverseNormalizationChart_equivariant n g⁻¹)
    (⟨RingHom.ker φ, inferInstance⟩ : PrimeSpectrum (reeQuotientInverseNormalization n))).trans
      (congrArg (fun x => (matrixCurveAction n g⁻¹).hom x) hx)

theorem reeMarkedInverseConjugate_other_native_upper_length (g : ReeMatrixGroup n)
    (hg : (g : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)
      (g⁻¹ • RingHom.ker φ) = (q n - 2 : ℕ) := by
  let U : PrimeSpectrum (reeQuotientInverseNormalization n) := ⟨g⁻¹ • RingHom.ker φ, inferInstance⟩
  have hp : reeQuotientInverseNormalizationChart n U = (matrixCurveAction n g⁻¹).hom (markedPoint n) :=
    reeMarkedInverseConjugate_chart_point n φ ha g
  have hx : reeQuotientInverseNormalizationChart n U ∈ reeMarkedOrbit n := ⟨g⁻¹, hp.symm⟩
  have hne : reeQuotientInverseNormalizationChart n U ≠ markedPoint n :=
    fun he => reeMarkedConjugate_other_point n g hg (hp.symm.trans he)
  exact reeOtherMarkedInverse_native_upper_length n U hx hne

theorem reeMarkedInverseConjugate_other_native_upper_eq_original_scheme (g : ReeMatrixGroup n)
    (hg : (g : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)
      (g⁻¹ • RingHom.ker φ) =
        Ladic.schemeStalkDifferentialLength (gluedCoverMap n)
          ((matrixCurveAction n g⁻¹).hom (markedPoint n)) :=
  (reeMarkedInverseConjugate_other_native_upper_length n φ ha g hg).trans
    (reeOtherMarked_upper_scheme_differential_length n _ ⟨g⁻¹, rfl⟩
      (reeMarkedConjugate_other_point n g hg)).symm
end Inverse

end Ree.RationalEquationField
