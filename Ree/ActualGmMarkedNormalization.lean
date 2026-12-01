/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualFreeBaseGm

/-! Retain the ambient projective-line normalization together with the
standard-Gm isomorphism. The wild branch is mapped to infinity; this
metadata is required for the original local Fourier comparison. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def baseStandardGmImmersion (n : ℕ) :
    Spec (.of (LaurentPolynomial (LaurentTower.Constants n))) ⟶ gluedBaseScheme n :=
  (baseOverlapGmIso n).inv ≫ baseOverlapImmersion n

theorem baseStandardGmImmersion_constants (n : ℕ) :
    baseStandardGmImmersion n ≫ baseStructure n = Spec.map (CommRingCat.ofHom
      (algebraMap (LaurentTower.Constants n) (LaurentPolynomial (LaurentTower.Constants n)))) := by
  rw [baseStandardGmImmersion, Category.assoc, ← baseOverlapGmIso_constants,
    Iso.inv_hom_id_assoc]

structure ReeGmMarkedNormalization (n : ℕ) where
  otherBranch : gluedBaseScheme n
  ambient : gluedBaseScheme n ≅ gluedBaseScheme n
  openIso : (reeFreeBaseOpen n).toScheme ≅
    Spec (.of (LaurentPolynomial (LaurentTower.Constants n)))
  otherBranch_ne : otherBranch ≠ reeQuotientCurve n (markedPoint n)
  branchLocus : reeFullDifferentialBranchLocus n =
    {reeQuotientCurve n (markedPoint n), otherBranch}
  wild_image : ambient.hom (reeQuotientCurve n (markedPoint n)) = baseInfinityPoint n
  tame_image : ambient.hom otherBranch = baseFinitePoint n 0
  ambient_constants : ambient.hom ≫ baseStructure n = baseStructure n
  open_fac : openIso.hom ≫ baseStandardGmImmersion n =
    (reeFreeBaseOpen n).ι ≫ ambient.hom

private theorem freeBaseGmIso_fac_exists (n : ℕ)
    (b : gluedBaseScheme n) (E : gluedBaseScheme n ≅ gluedBaseScheme n)
    (hb : reeFullDifferentialBranchLocus n = {reeQuotientCurve n (markedPoint n), b})
    (hEm : E.hom (reeQuotientCurve n (markedPoint n)) = baseInfinityPoint n)
    (hEb : E.hom b = baseFinitePoint n 0) :
    ∃ G : (reeFreeBaseOpen n).toScheme ≅
      Spec (.of (LaurentPolynomial (LaurentTower.Constants n))),
      G.hom ≫ baseStandardGmImmersion n = (reeFreeBaseOpen n).ι ≫ E.hom := by
  let f : (reeFreeBaseOpen n).toScheme ⟶ gluedBaseScheme n := (reeFreeBaseOpen n).ι ≫ E.hom
  have hr : Set.range f = Set.range (baseOverlapImmersion n) := by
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
      · have he : p.val = b := E.hom.isOpenEmbedding.injective (hz.trans hEb.symm)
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
  let A := IsOpenImmersion.isoOfRangeEq f (baseOverlapImmersion n) hr
  refine ⟨A ≪≫ baseOverlapGmIso n, ?_⟩
  change (A.hom ≫ (baseOverlapGmIso n).hom) ≫
    ((baseOverlapGmIso n).inv ≫ baseOverlapImmersion n) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr

theorem reeGmMarkedNormalization_nonempty {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (ReeGmMarkedNormalization n) := by
  obtain ⟨b, E, hbm, hb, hEm, hEb, hE⟩ := reeFullBranch_normalizing_automorphism hn
  obtain ⟨G, hG⟩ := freeBaseGmIso_fac_exists n b E hb hEm hEb
  exact ⟨⟨b, E, G, hbm, hb, hEm, hEb, hE, hG⟩⟩

def reeGmMarkedNormalization {n : ℕ} (hn : 1 ≤ n) : ReeGmMarkedNormalization n :=
  Classical.choice (reeGmMarkedNormalization_nonempty hn)

theorem reeGmMarkedNormalization_wild {n : ℕ} (hn : 1 ≤ n) :
    (reeGmMarkedNormalization hn).ambient.hom (reeQuotientCurve n (markedPoint n)) =
      baseInfinityPoint n := (reeGmMarkedNormalization hn).wild_image

theorem reeGmMarkedNormalization_tame {n : ℕ} (hn : 1 ≤ n) :
    (reeGmMarkedNormalization hn).ambient.hom (reeGmMarkedNormalization hn).otherBranch =
      baseFinitePoint n 0 := (reeGmMarkedNormalization hn).tame_image

theorem reeGmMarkedNormalization_open_fac {n : ℕ} (hn : 1 ≤ n) :
    (reeGmMarkedNormalization hn).openIso.hom ≫ baseStandardGmImmersion n =
      (reeFreeBaseOpen n).ι ≫ (reeGmMarkedNormalization hn).ambient.hom :=
  (reeGmMarkedNormalization hn).open_fac

theorem reeGmMarkedNormalization_constants {n : ℕ} (hn : 1 ≤ n) :
    (reeGmMarkedNormalization hn).openIso.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (LaurentTower.Constants n) (LaurentPolynomial (LaurentTower.Constants n)))) =
      (reeFreeBaseOpen n).ι ≫ baseStructure n := by
  rw [← baseStandardGmImmersion_constants, ← Category.assoc,
    reeGmMarkedNormalization_open_fac, Category.assoc,
    (reeGmMarkedNormalization hn).ambient_constants]

end Ree.RationalEquationField
