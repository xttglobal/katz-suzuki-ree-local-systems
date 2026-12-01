/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalReeOrbitSumCoordinateCurve
import Ree.ActualRationalBaseTranslationCharts
import Ree.FullActualBranchProfile

/-! Construct the finite value of the tame branch in the same orbit-sum
coordinate, and translate that coordinate to zero. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option autoImplicit false

def originalOrbitTameBranch {n : ℕ} (hn : 1 ≤ n) : gluedBaseScheme n :=
  (reeFull_positive_differential_branch_locus hn).choose

theorem originalOrbitTameBranch_profile {n : ℕ} (hn : 1 ≤ n) :
    originalOrbitTameBranch hn ≠ reeQuotientCurve n (markedPoint n) ∧
      reeFullDifferentialBranchLocus n =
        {reeQuotientCurve n (markedPoint n), originalOrbitTameBranch hn} :=
  (reeFull_positive_differential_branch_locus hn).choose_spec

theorem originalOrbitTameBranch_finite_value {n : ℕ} (hn : 1 ≤ n) :
    ∃ β : LaurentTower.Constants n,
      (originalReeOrbitSumCoordinateCurve n).hom (originalOrbitTameBranch hn) =
        baseFinitePoint n β := by
  let E := originalReeOrbitSumCoordinateCurve n
  have hp := originalOrbitTameBranch_profile hn
  have hnon : E.hom (originalOrbitTameBranch hn) ≠ genericPoint (gluedBaseScheme n) := by
    intro he
    have hb : originalOrbitTameBranch hn ∈ reeFullDifferentialBranchLocus n := hp.2 ▸ (by simp)
    exact reeFullDifferentialBranchLocus_nonGeneric n _ hb
      (E.hom.isOpenEmbedding.injective
        (he.trans (genericPoint_eq_of_isOpenImmersion E.hom).symm))
  obtain (⟨β, hβ⟩ | hi) := baseNonGeneric_actualPoint_cover n _ hnon
  · exact ⟨β, hβ.symm⟩
  · exact False.elim (hp.1 (E.hom.isOpenEmbedding.injective
      (hi.trans (originalReeOrbitSumCoordinateCurve_wild n).symm)))

def originalOrbitTameValue {n : ℕ} (hn : 1 ≤ n) : LaurentTower.Constants n :=
  (originalOrbitTameBranch_finite_value hn).choose

theorem originalOrbitTameValue_spec {n : ℕ} (hn : 1 ≤ n) :
    (originalReeOrbitSumCoordinateCurve n).hom (originalOrbitTameBranch hn) =
      baseFinitePoint n (originalOrbitTameValue hn) :=
  (originalOrbitTameBranch_finite_value hn).choose_spec

def originalOrbitBranchNormalizedCurve {n : ℕ} (hn : 1 ≤ n) :
    gluedBaseScheme n ≅ gluedBaseScheme n :=
  originalReeOrbitSumCoordinateCurve n ≪≫ baseTranslationAutomorphism n (-originalOrbitTameValue hn)

theorem originalOrbitBranchNormalizedCurve_wild {n : ℕ} (hn : 1 ≤ n) :
    (originalOrbitBranchNormalizedCurve hn).hom (reeQuotientCurve n (markedPoint n)) =
      baseInfinityPoint n := by
  change (baseTranslationAutomorphism n (-originalOrbitTameValue hn)).hom
    ((originalReeOrbitSumCoordinateCurve n).hom (reeQuotientCurve n (markedPoint n))) = _
  rw [originalReeOrbitSumCoordinateCurve_wild]
  exact baseTranslationAutomorphism_infinityPoint n _

theorem originalOrbitBranchNormalizedCurve_tame {n : ℕ} (hn : 1 ≤ n) :
    (originalOrbitBranchNormalizedCurve hn).hom (originalOrbitTameBranch hn) =
      baseFinitePoint n 0 := by
  change (baseTranslationAutomorphism n (-originalOrbitTameValue hn)).hom
    ((originalReeOrbitSumCoordinateCurve n).hom (originalOrbitTameBranch hn)) = _
  rw [originalOrbitTameValue_spec, baseTranslationAutomorphism_finitePoint, add_neg_cancel]

end Ree.RationalEquationField
