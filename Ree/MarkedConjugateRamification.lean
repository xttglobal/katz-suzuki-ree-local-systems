/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedOrdinaryConjugateSchemeRamification
public import Ree.MarkedInverseConjugateSchemeRamification
public import Ree.NormalizationBothChartsCover

/-! All marked-orbit indices of the three scheme maps, with
normalization chart selection discharged. The Weyl representative
exhibits upper index q-1 and middle wild index q cubed. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance markedConjProfileOrd_kernelPrime (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n) :
    (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance markedConjProfileInv_kernelPrime (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n) :
    (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ

def ReeMarkedOrdinaryConjugateIndexProfile (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n) : Prop :=
  ∀ g : ReeMatrixGroup n,
    (g⁻¹ • RingHom.ker φ).ramificationIdx (reeQuotientPolynomialRing n) = borelOrder n ∧
    ((g⁻¹ • RingHom.ker φ).under (reeIntermediateNormalization n)).ramificationIdx
      (reeQuotientPolynomialRing n) =
        (if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
          then 1 else q n ^ 3) ∧
    (g⁻¹ • RingHom.ker φ).ramificationIdx (reeIntermediateNormalization n) =
      (if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
        then borelOrder n else q n - 1)

def ReeMarkedInverseConjugateIndexProfile (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n) : Prop :=
  ∀ g : ReeMatrixGroup n,
    (g⁻¹ • RingHom.ker φ).ramificationIdx (reeQuotientInversePolynomialRing n) = borelOrder n ∧
    ((g⁻¹ • RingHom.ker φ).under (reeIntermediateInverseNormalization n)).ramificationIdx
      (reeQuotientInversePolynomialRing n) =
        (if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
          then 1 else q n ^ 3) ∧
    (g⁻¹ • RingHom.ker φ).ramificationIdx (reeIntermediateInverseNormalization n) =
      (if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
        then borelOrder n else q n - 1)

private theorem markedConjugateOrdinary_profile (n : ℕ)
    (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n) :
    ReeMarkedOrdinaryConjugateIndexProfile n φ := by
  intro g
  refine ⟨?_, ?_, ?_⟩
  · exact reeMarkedOrdinaryConjugate_full_index n φ ha g
  · exact reeMarkedOrdinaryConjugate_middle_index n φ ha g
  · exact reeMarkedOrdinaryConjugate_upper_index n φ ha g

private theorem markedConjugateInverse_profile (n : ℕ)
    (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n) :
    ReeMarkedInverseConjugateIndexProfile n φ := by
  intro g
  refine ⟨?_, ?_, ?_⟩
  · exact reeMarkedInverseConjugate_full_index n φ ha g
  · exact reeMarkedInverseConjugate_middle_index n φ ha g
  · exact reeMarkedInverseConjugate_upper_index n φ ha g

private theorem exists_or_conjugate_profile {α β : Type*} {P R : α → Prop} {Q S : β → Prop}
    (h : (∃ a, P a) ∨ (∃ b, Q b))
    (hR : ∀ a, P a → R a) (hS : ∀ b, Q b → S b) :
    (∃ a, P a ∧ R a) ∨ (∃ b, Q b ∧ S b) :=
  h.elim (fun ⟨a, ha⟩ => Or.inl ⟨a, ha, hR a ha⟩)
    (fun ⟨b, hb⟩ => Or.inr ⟨b, hb, hS b hb⟩)

theorem reeMarkedConjugate_native_profile_exists (n : ℕ) :
    (∃ φ : reeQuotientNormalization n →+* LaurentTower.Constants n,
      Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n ∧
        ReeMarkedOrdinaryConjugateIndexProfile n φ) ∨
    (∃ φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n,
      Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n ∧
        ReeMarkedInverseConjugateIndexProfile n φ) :=
  exists_or_conjugate_profile (reeQuotientNormalization_fieldPoint_factors n (markedGeometricPoint n))
    (markedConjugateOrdinary_profile n) (markedConjugateInverse_profile n)

theorem reeMarkedConjugate_full_scheme_index (n : ℕ) (g : ReeMatrixGroup n) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve n)
      ((matrixCurveAction n g⁻¹).hom (markedPoint n)) = borelOrder n := by
  rcases reeQuotientNormalization_fieldPoint_factors n (markedGeometricPoint n) with
    ⟨φ, ha⟩ | ⟨φ, ha⟩
  · exact reeMarkedOrdinaryConjugate_full_scheme_index n φ ha g
  · exact reeMarkedInverseConjugate_full_scheme_index n φ ha g

theorem reeMarkedConjugate_upper_scheme_index (n : ℕ) (g : ReeMatrixGroup n) :
    Ladic.schemeStalkRamificationIndex (gluedCoverMap n)
      ((matrixCurveAction n g⁻¹).hom (markedPoint n)) =
        if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
          then borelOrder n else q n - 1 := by
  rcases reeQuotientNormalization_fieldPoint_factors n (markedGeometricPoint n) with
    ⟨φ, ha⟩ | ⟨φ, ha⟩
  · exact reeMarkedOrdinaryConjugate_upper_scheme_index n φ ha g
  · exact reeMarkedInverseConjugate_upper_scheme_index n φ ha g

theorem reeMarkedConjugate_middle_scheme_index (n : ℕ) (g : ReeMatrixGroup n) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (gluedCoverMap n ((matrixCurveAction n g⁻¹).hom (markedPoint n))) =
        if (g : ReeBorelCosets n) = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
          then 1 else q n ^ 3 := by
  rcases reeQuotientNormalization_fieldPoint_factors n (markedGeometricPoint n) with
    ⟨φ, ha⟩ | ⟨φ, ha⟩
  · exact reeMarkedOrdinaryConjugate_middle_scheme_index n φ ha g
  · exact reeMarkedInverseConjugate_middle_scheme_index n φ ha g

theorem reeMarkedWeyl_upper_scheme_index (n : ℕ) :
    Ladic.schemeStalkRamificationIndex (gluedCoverMap n)
      ((matrixCurveAction n (matrixGroupWeyl n)⁻¹).hom (markedPoint n)) = q n - 1 :=
  (reeMarkedConjugate_upper_scheme_index n (matrixGroupWeyl n)).trans
    (if_neg (matrixMarkedCosets_weyl_ne_one n))

theorem reeMarkedWeyl_middle_scheme_index (n : ℕ) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (gluedCoverMap n ((matrixCurveAction n (matrixGroupWeyl n)⁻¹).hom (markedPoint n))) = q n ^ 3 :=
  (reeMarkedConjugate_middle_scheme_index n (matrixGroupWeyl n)).trans
    (if_neg (matrixMarkedCosets_weyl_ne_one n))

end Ree.RationalEquationField
