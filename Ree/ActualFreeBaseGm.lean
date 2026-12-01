/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualRationalTwoPointNormalization
public import Mathlib.Algebra.Polynomial.Laurent

/-! The free base of the original full Ree quotient is isomorphic to the
standard multiplicative-group scheme Spec k[T,T^-1], for n≥1. The two
branch points are normalized by proved automorphisms of the original
rational base, and the original chart overlap is compared with Laurent
polynomials by the uniqueness of localization. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def baseOverlapImmersion (n : ℕ) : overlapBaseScheme n ⟶ gluedBaseScheme n :=
  overlapBaseToAffine n ≫ affineBaseToGlued n

instance baseOverlapImmersion_open (n : ℕ) : IsOpenImmersion (baseOverlapImmersion n) :=
  inferInstanceAs (IsOpenImmersion (overlapBaseToAffine n ≫ affineBaseToGlued n))

instance baseOverlap_integral (n : ℕ) : IsIntegral (overlapBaseScheme n) :=
  inferInstanceAs (IsIntegral (Spec (.of (overlapBase n))))

theorem baseOverlapImmersion_range (n : ℕ) :
    Set.range (baseOverlapImmersion n) =
      ({baseFinitePoint n 0, baseInfinityPoint n} : Set (gluedBaseScheme n))ᶜ := by
  ext b
  constructor
  · rintro ⟨w, rfl⟩ hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with hz | hinf
    · have hw : (⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩ :
          Spec (.of (PolynomialBase n))) ∈ Set.range (overlapBaseToAffine n) := by
        refine ⟨w, ?_⟩
        exact (affineBaseToGlued n).isOpenEmbedding.injective hz
      change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap (PolynomialBase n) (overlapBase n))) at hw
      rw [PrimeSpectrum.localization_away_comap_range (overlapBase n) (X : PolynomialBase n)] at hw
      exact hw ((Ladic.polynomialPointIdeal_X_mem_iff (0 : LaurentTower.Constants n)).mpr rfl)
    · exact baseInfinityPoint_not_mem_affine n ⟨overlapBaseToAffine n w, hinf⟩
  · intro hb
    by_cases hbg : b = genericPoint (gluedBaseScheme n)
    · refine ⟨genericPoint (overlapBaseScheme n), ?_⟩
      exact (genericPoint_eq_of_isOpenImmersion (baseOverlapImmersion n)).trans hbg.symm
    · obtain (⟨c, hc⟩ | hinf) := baseNonGeneric_actualPoint_cover n b hbg
      · have hc0 : c ≠ 0 := by
          intro he
          subst c
          exact hb (by rw [← hc]; simp)
        let P : Spec (.of (PolynomialBase n)) := ⟨Ladic.polynomialPointIdeal c, inferInstance⟩
        have hp : P ∈ Set.range (overlapBaseToAffine n) := by
          change P ∈ Set.range (PrimeSpectrum.comap (algebraMap (PolynomialBase n) (overlapBase n)))
          rw [PrimeSpectrum.localization_away_comap_range (overlapBase n) (X : PolynomialBase n)]
          exact fun h => hc0 ((Ladic.polynomialPointIdeal_X_mem_iff c).mp h)
        obtain ⟨w, hw⟩ := hp
        exact ⟨w, (congrArg (affineBaseToGlued n) hw).trans hc⟩
      · exact False.elim (hb (by rw [hinf]; simp))

def baseOverlapLaurentEquiv (n : ℕ) :
    overlapBase n ≃ₐ[PolynomialBase n] LaurentPolynomial (LaurentTower.Constants n) :=
  IsLocalization.algEquiv (Submonoid.powers (X : PolynomialBase n))
    (overlapBase n) (LaurentPolynomial (LaurentTower.Constants n))

def baseOverlapGmIso (n : ℕ) :
    overlapBaseScheme n ≅ Spec (.of (LaurentPolynomial (LaurentTower.Constants n))) :=
  (Scheme.Spec.mapIso (baseOverlapLaurentEquiv n).toRingEquiv.toCommRingCatIso.op).symm

theorem baseOverlapGmIso_constants (n : ℕ) :
    (baseOverlapGmIso n).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n)
        (LaurentPolynomial (LaurentTower.Constants n)))) =
      baseOverlapImmersion n ≫ baseStructure n := by
  rw [baseOverlapImmersion, Category.assoc, affineBase_structure]
  change Spec.map (CommRingCat.ofHom (baseOverlapLaurentEquiv n).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n)
        (LaurentPolynomial (LaurentTower.Constants n)))) =
    Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (overlapBase n))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (PolynomialBase n)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro c
  change (baseOverlapLaurentEquiv n).symm
      (algebraMap (LaurentTower.Constants n) (LaurentPolynomial (LaurentTower.Constants n)) c) =
    algebraMap (PolynomialBase n) (overlapBase n)
      (algebraMap (LaurentTower.Constants n) (PolynomialBase n) c)
  have hc : algebraMap (LaurentTower.Constants n)
      (LaurentPolynomial (LaurentTower.Constants n)) c =
      algebraMap (PolynomialBase n) (LaurentPolynomial (LaurentTower.Constants n))
        (algebraMap (LaurentTower.Constants n) (PolynomialBase n) c) := by
    simp [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.algebraMap_eq, Polynomial.toLaurent_C]
  rw [hc]
  exact (baseOverlapLaurentEquiv n).symm.commutes _

theorem reeFreeBaseGmIso_over_constants_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ E : (reeFreeBaseOpen n).toScheme ≅
      Spec (.of (LaurentPolynomial (LaurentTower.Constants n))),
      E.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (LaurentTower.Constants n) (LaurentPolynomial (LaurentTower.Constants n)))) =
        (reeFreeBaseOpen n).ι ≫ baseStructure n := by
  obtain ⟨b, E, hbm, hb, hEm, hEb, hE⟩ := reeFullBranch_normalizing_automorphism hn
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
  change (A.hom ≫ (baseOverlapGmIso n).hom) ≫ _ = _
  rw [Category.assoc, baseOverlapGmIso_constants, ← Category.assoc]
  rw [IsOpenImmersion.isoOfRangeEq_hom_fac]
  change ((reeFreeBaseOpen n).ι ≫ E.hom) ≫ baseStructure n = _
  rw [Category.assoc, hE]

theorem reeFreeBaseGmIso_exists {n : ℕ} (hn : 1 ≤ n) :
    Nonempty ((reeFreeBaseOpen n).toScheme ≅
      Spec (.of (LaurentPolynomial (LaurentTower.Constants n)))) :=
  ⟨(reeFreeBaseGmIso_over_constants_exists hn).choose⟩

def reeFreeBaseGmIso {n : ℕ} (hn : 1 ≤ n) :
    (reeFreeBaseOpen n).toScheme ≅ Spec (.of (LaurentPolynomial (LaurentTower.Constants n))) :=
  (reeFreeBaseGmIso_over_constants_exists hn).choose

theorem reeFreeBaseGmIso_constants {n : ℕ} (hn : 1 ≤ n) :
    (reeFreeBaseGmIso hn).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (LaurentTower.Constants n) (LaurentPolynomial (LaurentTower.Constants n)))) =
      (reeFreeBaseOpen n).ι ≫ baseStructure n :=
  (reeFreeBaseGmIso_over_constants_exists hn).choose_spec

end Ree.RationalEquationField
