/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalReeOrbitSumTameValue
import Ree.ActualGmProetaleTorsor

/-! A marked multiplicative-group presentation determined by the
orbit-sum coordinate tau-beta. Both branch points are retained. The
original marked cover is transported by an explicit base isomorphism,
rather than identified with an arbitrarily scaled presentation. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option autoImplicit false

theorem originalOrbitBranchNormalizedCurve_constants {n : ℕ} (hn : 1 ≤ n) :
    (originalOrbitBranchNormalizedCurve hn).hom ≫ baseStructure n = baseStructure n := by
  change ((baseRationalAutomorphism n (originalReeOrbitSumCoordinateChange n)).hom ≫
    (baseRationalAutomorphism n
      (baseCoordinateTranslation n (-originalOrbitTameValue hn))).hom) ≫ baseStructure n = _
  rw [Category.assoc, baseRationalAutomorphism_constants,
    baseRationalAutomorphism_constants]

private theorem normalizedFreeRange {n : ℕ} (hn : 1 ≤ n) :
    Set.range ((reeFreeBaseOpen n).ι ≫ (originalOrbitBranchNormalizedCurve hn).hom) =
      Set.range (baseOverlapImmersion n) := by
  let E := originalOrbitBranchNormalizedCurve hn
  have hb := (originalOrbitTameBranch_profile hn).2
  have hEm := originalOrbitBranchNormalizedCurve_wild hn
  have hEb := originalOrbitBranchNormalizedCurve_tame hn
  rw [baseOverlapImmersion_range]
  ext z
  constructor
  · rintro ⟨p, rfl⟩ hz
    have hp : p.val ∉ reeFullDifferentialBranchLocus n := by
      have hp := p.property
      change p.val ∉ reeFixedImageSet n at hp
      rw [reeFixedImageSet_eq_differential_branch] at hp
      exact hp
    change E.hom p.val ∈ {baseFinitePoint n 0, baseInfinityPoint n} at hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · have he : p.val = originalOrbitTameBranch hn :=
        E.hom.isOpenEmbedding.injective (hz.trans hEb.symm)
      exact hp (by rw [he, hb]; simp)
    · have he : p.val = reeQuotientCurve n (markedPoint n) :=
        E.hom.isOpenEmbedding.injective (hz.trans hEm.symm)
      exact hp (by rw [he, hb]; simp)
  · intro hz
    obtain ⟨x, hx⟩ := E.hom.surjective z
    have hxU : x ∈ reeFreeBaseOpen n := by
      change x ∉ reeFixedImageSet n
      rw [reeFixedImageSet_eq_differential_branch, hb]
      intro hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      apply hz
      rcases hm with hm | hm
      · rw [← hx, hm, hEm]
        simp
      · rw [← hx, hm, hEb]
        simp
    exact ⟨⟨x, hxU⟩, hx⟩

def originalOrbitBranchGmIso {n : ℕ} (hn : 1 ≤ n) :
    (reeFreeBaseOpen n).toScheme ≅
      Spec (.of (LaurentPolynomial (LaurentTower.Constants n))) :=
  IsOpenImmersion.isoOfRangeEq
    ((reeFreeBaseOpen n).ι ≫ (originalOrbitBranchNormalizedCurve hn).hom)
    (baseOverlapImmersion n) (normalizedFreeRange hn) ≪≫ baseOverlapGmIso n

theorem originalOrbitBranchGmIso_fac {n : ℕ} (hn : 1 ≤ n) :
    (originalOrbitBranchGmIso hn).hom ≫ baseStandardGmImmersion n =
      (reeFreeBaseOpen n).ι ≫ (originalOrbitBranchNormalizedCurve hn).hom := by
  dsimp only [originalOrbitBranchGmIso, baseStandardGmImmersion]
  rw [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (normalizedFreeRange hn)

def originalOrbitBranchMarkedNormalization {n : ℕ} (hn : 1 ≤ n) :
    ReeGmMarkedNormalization n where
  otherBranch := originalOrbitTameBranch hn
  ambient := originalOrbitBranchNormalizedCurve hn
  openIso := originalOrbitBranchGmIso hn
  otherBranch_ne := (originalOrbitTameBranch_profile hn).1
  branchLocus := (originalOrbitTameBranch_profile hn).2
  wild_image := originalOrbitBranchNormalizedCurve_wild hn
  tame_image := originalOrbitBranchNormalizedCurve_tame hn
  ambient_constants := originalOrbitBranchNormalizedCurve_constants hn
  open_fac := originalOrbitBranchGmIso_fac hn

def originalMarkedToOrbitBranchGmIso {n : ℕ} (hn : 1 ≤ n) : actualGm n ≅ actualGm n :=
  (reeGmMarkedNormalization hn).openIso.symm ≪≫ originalOrbitBranchGmIso hn

def originalOrbitBranchMarkedCover {n : ℕ} (hn : 1 ≤ n) :
    (reeFreeSourceOpen n).toScheme ⟶ actualGm n :=
  reeFreeCover n ≫ (originalOrbitBranchGmIso hn).hom

instance originalOrbitBranchMarkedCover_etale {n : ℕ} (hn : 1 ≤ n) :
    Etale (originalOrbitBranchMarkedCover hn) :=
  inferInstanceAs (Etale (reeFreeCover n ≫ (originalOrbitBranchGmIso hn).hom))

instance originalOrbitBranchMarkedCover_finite {n : ℕ} (hn : 1 ≤ n) :
    IsFinite (originalOrbitBranchMarkedCover hn) :=
  inferInstanceAs (IsFinite (reeFreeCover n ≫ (originalOrbitBranchGmIso hn).hom))

theorem originalOrbitBranchMarkedCover_original {n : ℕ} (hn : 1 ≤ n) :
    reeActualMarkedGmCover hn ≫ (originalMarkedToOrbitBranchGmIso hn).hom =
      originalOrbitBranchMarkedCover hn := by
  change (reeFreeCover n ≫ (reeGmMarkedNormalization hn).openIso.hom) ≫
    ((reeGmMarkedNormalization hn).openIso.inv ≫ (originalOrbitBranchGmIso hn).hom) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

theorem originalOrbitBranchMarkedCover_full {n : ℕ} (hn : 1 ≤ n) :
    originalOrbitBranchMarkedCover hn ≫ baseStandardGmImmersion n =
      (reeFreeSourceOpen n).ι ≫ reeQuotientCurve n ≫
        (originalOrbitBranchNormalizedCurve hn).hom := by
  have hcover : reeFreeCover n ≫ (reeFreeBaseOpen n).ι =
      (reeFreeSourceOpen n).ι ≫ reeQuotientCurve n := morphismRestrict_ι _ _
  rw [originalOrbitBranchMarkedCover, Category.assoc, originalOrbitBranchGmIso_fac,
    ← Category.assoc, hcover, Category.assoc]

end Ree.RationalEquationField
