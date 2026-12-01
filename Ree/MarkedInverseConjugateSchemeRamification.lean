/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedInverseConjugateRamification
public import Ree.NormalizationDifferentLengthScheme
public import Ladic.NormalizationChartPointAction

/-! The marked orbit's full, middle and upper index profiles are
transported to the original three scheme maps and original acted-on points. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

private theorem algebraChart_stalk_index {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (i : Spec (.of B) ⟶ X) (j : Spec (.of A) ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (Q : PrimeSpectrum B) :
    Ladic.schemeStalkRamificationIndex f (i Q) = Q.asIdeal.ramificationIdx A :=
  (Ladic.schemeStalkRamificationIndex_chart f _ i j h Q).trans
    (Ladic.schemeStalkRamificationIndex_Spec (CommRingCat.ofHom (algebraMap A B)) Q)

local instance markedInvConjScheme_kernelPrime (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n) :
    (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance markedInvConjScheme_conjugatePrime (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n) (g : ReeMatrixGroup n) :
    (g⁻¹ • RingHom.ker φ).IsPrime := Ideal.IsPrime.smul (g⁻¹)

variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)
include ha

private theorem markedInverseConjugate_chart_point (g : ReeMatrixGroup n) :
    reeQuotientInverseNormalizationChart n
      (⟨g⁻¹ • RingHom.ker φ, inferInstance⟩ : PrimeSpectrum (reeQuotientInverseNormalization n)) =
        (matrixCurveAction n g⁻¹).hom (markedPoint n) := by
  have hx := (Ladic.normalizationChart_kernelPoint_value (reeQuotientInverseNormalizationChart n)
    φ (markedGeometricPoint n) ha).trans (markedGeometricPoint_value n _)
  exact (Ladic.normalizationChart_smul_point (reeQuotientInverseNormalizationChart n)
    g⁻¹ (matrixCurveAction n g⁻¹).hom (reeQuotientInverseNormalizationChart_equivariant n g⁻¹)
    (⟨RingHom.ker φ, inferInstance⟩ : PrimeSpectrum (reeQuotientInverseNormalization n))).trans
      (congrArg (fun x => (matrixCurveAction n g⁻¹).hom x) hx)

theorem reeMarkedInverseConjugate_full_scheme_index (g : ReeMatrixGroup n) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve n)
      ((matrixCurveAction n g⁻¹).hom (markedPoint n)) = borelOrder n :=
  (congrArg (Ladic.schemeStalkRamificationIndex (reeQuotientCurve n))
    (markedInverseConjugate_chart_point n φ ha g)).symm.trans
      ((algebraChart_stalk_index (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n)
        (reeQuotientInverseAffineBaseChart n) (reeQuotientInverseNormalizationChart_over n)
        (⟨g⁻¹ • RingHom.ker φ, inferInstance⟩ : PrimeSpectrum (reeQuotientInverseNormalization n))).trans
          (reeMarkedInverseConjugate_full_index n φ ha g))

theorem reeMarkedInverseConjugate_upper_scheme_index (g : ReeMatrixGroup n) :
    Ladic.schemeStalkRamificationIndex (gluedCoverMap n)
      ((matrixCurveAction n g⁻¹).hom (markedPoint n)) =
        if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
          then borelOrder n else q n - 1 :=
  (congrArg (Ladic.schemeStalkRamificationIndex (gluedCoverMap n))
    (markedInverseConjugate_chart_point n φ ha g)).symm.trans
      ((reeInverseNormalizationTower_stalk_index n
        (⟨g⁻¹ • RingHom.ker φ, inferInstance⟩ : PrimeSpectrum (reeQuotientInverseNormalization n))).trans
          (reeMarkedInverseConjugate_upper_index n φ ha g))

theorem reeMarkedInverseConjugate_middle_scheme_index (g : ReeMatrixGroup n) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (gluedCoverMap n ((matrixCurveAction n g⁻¹).hom (markedPoint n))) =
        if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
          then 1 else q n ^ 3 := by
  let P : PrimeSpectrum (reeQuotientInverseNormalization n) := ⟨g⁻¹ • RingHom.ker φ, inferInstance⟩
  have hi := (reeInverseNormalizationTower_prime_image n P).trans
    (congrArg (gluedCoverMap n) (markedInverseConjugate_chart_point n φ ha g))
  exact (congrArg (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)) hi).symm.trans
    ((reeIntermediateInverseNormalization_stalk_ramification n
      (⟨P.asIdeal.under (reeIntermediateInverseNormalization n), inferInstance⟩ :
        PrimeSpectrum (reeIntermediateInverseNormalization n))).trans
          (reeMarkedInverseConjugate_middle_index n φ ha g))

end Ree.RationalEquationField
