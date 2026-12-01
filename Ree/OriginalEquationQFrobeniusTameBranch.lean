/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalEquationQFrobeniusQuotientCurve
import Ree.ActualFreeBaseBranchComplement

/-! The unique tame branch of the original full quotient is fixed by the
canonical coefficient q-Frobenius. Fixedness follows from the
scheme-theoretic equalizers and the two-branch theorem, rather than from
a chosen rational-coordinate marking. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false

theorem originalEquationQFrobeniusCurve_fixedLocus (n : ℕ) (g : ReeMatrixGroup n)
    (x : gluedScheme n) (hx : x ∈ reeFixedLocus n g) :
    (originalEquationQFrobeniusCurve n).hom x ∈ reeFixedLocus n g := by
  obtain ⟨z, rfl⟩ := hx
  let p := reeFixedInclusion n g ≫ (originalEquationQFrobeniusCurve n).hom
  have hc : reeFixedInclusion n g ≫ (matrixCurveAction n g).hom = reeFixedInclusion n g := by
    have h := equalizer.condition (matrixCurveAction n g).hom (𝟙 (gluedScheme n))
    change reeFixedInclusion n g ≫ (matrixCurveAction n g).hom =
      reeFixedInclusion n g ≫ 𝟙 (gluedScheme n) at h
    exact h.trans (Category.comp_id _)
  have hp : p ≫ (matrixCurveAction n g).hom = p ≫ 𝟙 (gluedScheme n) := by
    change (reeFixedInclusion n g ≫ (originalEquationQFrobeniusCurve n).hom) ≫
        (matrixCurveAction n g).hom =
      (reeFixedInclusion n g ≫ (originalEquationQFrobeniusCurve n).hom) ≫ 𝟙 (gluedScheme n)
    rw [Category.assoc, originalEquationQFrobeniusCurve_commutes]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ (originalEquationQFrobeniusCurve n).hom) hc)).trans
        (Category.comp_id _).symm
  refine ⟨(equalizer.lift p hp) z, ?_⟩
  exact congrArg (fun f : reeFixedScheme n g ⟶ gluedScheme n => f z)
    (equalizer.lift_ι p hp)

theorem originalQuotientQFrobeniusCurve_branch (n : ℕ) (b : gluedBaseScheme n)
    (hb : b ∈ reeFullDifferentialBranchLocus n) :
    (originalQuotientQFrobeniusCurve n).hom b ∈ reeFullDifferentialBranchLocus n := by
  rw [← reeFixedImageSet_eq_differential_branch] at hb ⊢
  obtain ⟨g, x, hx, hxb⟩ := Set.mem_iUnion.mp hb
  apply Set.mem_iUnion.mpr
  refine ⟨g, (originalEquationQFrobeniusCurve n).hom x,
    originalEquationQFrobeniusCurve_fixedLocus n g.val x hx, ?_⟩
  have h := congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x)
    (originalQuotientQFrobeniusCurve_cover n)
  change reeQuotientCurve n ((originalEquationQFrobeniusCurve n).hom x) =
    (originalQuotientQFrobeniusCurve n).hom (reeQuotientCurve n x) at h
  exact h.trans (congrArg (originalQuotientQFrobeniusCurve n).hom hxb)

theorem originalQuotientQFrobeniusCurve_tame (n : ℕ) (b : gluedBaseScheme n)
    (hbm : b ≠ reeQuotientCurve n (markedPoint n))
    (hb : reeFullDifferentialBranchLocus n = {reeQuotientCurve n (markedPoint n), b}) :
    (originalQuotientQFrobeniusCurve n).hom b = b := by
  have hbranch := originalQuotientQFrobeniusCurve_branch n b (hb ▸ (by simp))
  rw [hb] at hbranch
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbranch
  rcases hbranch with h | h
  · have he : b = reeQuotientCurve n (markedPoint n) :=
      (originalQuotientQFrobeniusCurve n).hom.isOpenEmbedding.injective
        (h.trans (originalQuotientQFrobeniusCurve_wild n).symm)
    exact False.elim (hbm he)
  · exact h

theorem originalFullTameBranch_qFrobenius_fixed {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : gluedBaseScheme n, b ≠ reeQuotientCurve n (markedPoint n) ∧
      reeFullDifferentialBranchLocus n = {reeQuotientCurve n (markedPoint n), b} ∧
      (originalQuotientQFrobeniusCurve n).hom b = b := by
  obtain ⟨b, hbm, hb⟩ := reeFull_positive_differential_branch_locus hn
  exact ⟨b, hbm, hb, originalQuotientQFrobeniusCurve_tame n b hbm hb⟩

end Ree.RationalEquationField
