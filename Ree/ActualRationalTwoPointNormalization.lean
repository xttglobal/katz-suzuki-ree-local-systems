/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualRationalBaseInversionCharts
public import Ree.ActualFreeBaseBranchComplement

/-! Automorphisms of the original rational quotient normalize any two
distinct closed points to infinity and zero, preserving the
algebraically closed constant base. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem baseIso_nonGeneric (n : ℕ) (E : gluedBaseScheme n ≅ gluedBaseScheme n)
    (x : gluedBaseScheme n) (hx : x ≠ genericPoint (gluedBaseScheme n)) :
    E.hom x ≠ genericPoint (gluedBaseScheme n) := by
  intro he
  exact hx (E.hom.isOpenEmbedding.injective
    (he.trans (genericPoint_eq_of_isOpenImmersion E.hom).symm))

theorem baseMovePointToInfinity_exists (n : ℕ) (x : gluedBaseScheme n)
    (hx : x ≠ genericPoint (gluedBaseScheme n)) :
    ∃ E : gluedBaseScheme n ≅ gluedBaseScheme n,
      E.hom x = baseInfinityPoint n ∧ E.hom ≫ baseStructure n = baseStructure n := by
  obtain (⟨c, hc⟩ | hinf) := baseNonGeneric_actualPoint_cover n x hx
  · refine ⟨baseTranslationAutomorphism n (-c) ≪≫ baseInversionAutomorphism n, ?_, ?_⟩
    · change (baseInversionAutomorphism n).hom
        ((baseTranslationAutomorphism n (-c)).hom x) = _
      rw [← hc, baseTranslationAutomorphism_finitePoint, add_neg_cancel]
      exact baseInversionAutomorphism_zero n
    · change ((baseTranslationAutomorphism n (-c)).hom ≫
        (baseInversionAutomorphism n).hom) ≫ baseStructure n = _
      rw [Category.assoc]
      change (baseTranslationAutomorphism n (-c)).hom ≫
        ((baseRationalAutomorphism n
          (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).symm).hom ≫
          baseStructure n) = _
      rw [baseRationalAutomorphism_constants]
      exact baseRationalAutomorphism_constants n (baseCoordinateTranslation n (-c))
  · exact ⟨Iso.refl _, hinf, Category.id_comp _⟩

theorem baseTwoPointsNormalize_exists (n : ℕ) (x y : gluedBaseScheme n)
    (hx : x ≠ genericPoint (gluedBaseScheme n))
    (hy : y ≠ genericPoint (gluedBaseScheme n)) (hxy : y ≠ x) :
    ∃ E : gluedBaseScheme n ≅ gluedBaseScheme n,
      E.hom x = baseInfinityPoint n ∧ E.hom y = baseFinitePoint n 0 ∧
        E.hom ≫ baseStructure n = baseStructure n := by
  obtain ⟨A, hAx, hA⟩ := baseMovePointToInfinity_exists n x hx
  have hn := baseIso_nonGeneric n A y hy
  have hni : A.hom y ≠ baseInfinityPoint n := by
    intro he
    exact hxy (A.hom.isOpenEmbedding.injective (he.trans hAx.symm))
  obtain (⟨d, hd⟩ | hinf) := baseNonGeneric_actualPoint_cover n (A.hom y) hn
  · refine ⟨A ≪≫ baseTranslationAutomorphism n (-d), ?_, ?_, ?_⟩
    · change (baseTranslationAutomorphism n (-d)).hom (A.hom x) = _
      rw [hAx]
      exact baseTranslationAutomorphism_infinityPoint n (-d)
    · change (baseTranslationAutomorphism n (-d)).hom (A.hom y) = _
      rw [← hd, baseTranslationAutomorphism_finitePoint, add_neg_cancel]
    · change (A.hom ≫ (baseTranslationAutomorphism n (-d)).hom) ≫ baseStructure n = _
      rw [Category.assoc]
      change A.hom ≫ ((baseRationalAutomorphism n (baseCoordinateTranslation n (-d))).hom ≫
        baseStructure n) = _
      rw [baseRationalAutomorphism_constants, hA]
  · exact False.elim (hni hinf)

theorem reeFullBranch_normalizing_automorphism {n : ℕ} (hn : 1 ≤ n) :
    ∃ (b : gluedBaseScheme n) (E : gluedBaseScheme n ≅ gluedBaseScheme n),
      b ≠ reeQuotientCurve n (markedPoint n) ∧
      reeFullDifferentialBranchLocus n = {reeQuotientCurve n (markedPoint n), b} ∧
      E.hom (reeQuotientCurve n (markedPoint n)) = baseInfinityPoint n ∧
      E.hom b = baseFinitePoint n 0 ∧ E.hom ≫ baseStructure n = baseStructure n := by
  obtain ⟨b, hbm, hb⟩ := reeFull_positive_differential_branch_locus hn
  have hmb := reeFullDifferentialBranchLocus_nonGeneric n _
    (reeFull_marked_mem_differential_branch n)
  have hbb : b ≠ genericPoint (gluedBaseScheme n) :=
    reeFullDifferentialBranchLocus_nonGeneric n b (hb ▸ (by simp))
  obtain ⟨E, hEm, hEb, hE⟩ := baseTwoPointsNormalize_exists n _ b hmb hbb hbm
  exact ⟨b, E, hbm, hb, hEm, hEb, hE⟩

end Ree.RationalEquationField
