/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossBoundary
import ReeGeometryGenerators

/-! The semilinear automorphism of the full compact pair preserves the common
nonzero open. Its restriction is defined on that open. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory AlgebraicGeometry Ladic Polynomial
open Katz.GaussChartSpecialization Ree.InfinityChart Ree.LaurentTower
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem image_preserves {α : Type*} (e : α ≃ α) (S : Set α)
    (h : ∀ x, e x ∈ S ↔ x ∈ S) : e '' S = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).2 hy
  · intro hx
    refine ⟨e.symm x, (h (e.symm x)).1 ?_, e.apply_symm_apply x⟩
    rwa [e.apply_symm_apply]

variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s η : Kˣ) (σ : K ≃+* K)
variable (hσ : σ (s : K) = ((η * s : Kˣ) : K)) (hη : η ^ (q n - 1) = 1)
local notation "A" => OriginalLocalFourierProductAlgebra n (s : K)
local notation "B" => QuadraticLocalCurveAlgebra n (s : K)
local notation "curveIso" => originalGeometryFibreAffineIso n (s : K) s.ne_zero
local notation "j" => originalGeometryFibreOpen n (s : K) s.ne_zero
local notation "α" => originalGeometryProductRingAction n σ s η hσ hη
local notation "β" => originalGeometryQuadraticRingAction n σ s η hσ hη

private theorem preserveNonzeroX :
    Set.range (toAffine n (s : K) ≫ Spec.map (CommRingCat.ofHom (β).toRingHom)) =
      Set.range (toAffine n (s : K)) := by
  let x := quadraticLocalCurveX n (s : K)
  let φ := Spec.map (CommRingCat.ofHom (β).toRingHom)
  letI := (affineOverlapMap n (s : K)).toAlgebra
  letI : IsLocalization.Away x (OverlapAlgebra n (s : K)) :=
    affineOverlapMap_localization n (s : K)
  have hr : Set.range (toAffine n (s : K)) = (PrimeSpectrum.basicOpen x).carrier :=
    PrimeSpectrum.localization_away_comap_range (OverlapAlgebra n (s : K)) x
  have hmap : β x = algebraMap K[X] B (C
      (↑(η ^ (a n * ((e n - 1) / 2))) : K)) * x := by
    change β (algebraMap K[X] B X) = _
    rw [originalGeometryQuadraticRingAction_base, originalGeometryPolynomialAction_apply,
      Polynomial.map_X, X_comp, map_mul]
    rfl
  have hc : IsUnit (algebraMap K[X] B (C
      (↑(η ^ (a n * ((e n - 1) / 2))) : K))) :=
    (η ^ (a n * ((e n - 1) / 2))).isUnit.map ((algebraMap K[X] B).comp Polynomial.C)
  have he : Function.Bijective φ := (Scheme.Spec.mapIso (β).toCommRingCatIso.op).hom.homeomorph.bijective
  have himage : φ '' (PrimeSpectrum.basicOpen x).carrier = (PrimeSpectrum.basicOpen x).carrier := by
    apply image_preserves (Equiv.ofBijective φ he)
    intro z
    change x ∉ (PrimeSpectrum.comap (β).toRingHom z).asIdeal ↔ x ∉ z.asIdeal
    change β x ∉ z.asIdeal ↔ x ∉ z.asIdeal
    rw [hmap]
    have hh : ∀ y, y ∈ z.asIdeal →
        algebraMap K[X] B (C (↑(η ^ (a n * ((e n - 1) / 2))) : K)) * y ∈ z.asIdeal :=
      fun y hy => Ideal.mul_mem_left _ _ hy
    exact not_congr (⟨fun hy => (z.isPrime.mem_or_mem hy).resolve_left
      (fun h => z.isPrime.ne_top (z.asIdeal.eq_top_of_isUnit_mem h hc)),
      hh x⟩)
  have hcompose : ⇑(toAffine n (s : K) ≫ φ) = φ ∘ toAffine n (s : K) :=
    funext (Scheme.Hom.comp_apply _ _)
  rw [hcompose, Set.range_comp, hr]
  exact himage

theorem semilinearConjugacy :
    Spec.map (CommRingCat.ofHom (α).toRingHom) ≫ (curveIso).hom =
      (curveIso).hom ≫ Spec.map (CommRingCat.ofHom (β).toRingHom) := by
  letI := quadraticCurveQuotientAlgebra n (s : K)
  let E := (originalLocalFourierProductCurveEquiv n (s : K) s.ne_zero).toRingEquiv
  have he : (α).toRingHom.comp E.symm.toRingHom = E.symm.toRingHom.comp (β).toRingHom := by
    apply RingHom.ext
    intro x
    change E.symm (β (E (E.symm x))) = E.symm (β x)
    rw [E.apply_symm_apply]
  change Spec.map (CommRingCat.ofHom (α).toRingHom) ≫
    Spec.map (CommRingCat.ofHom E.symm.toRingHom) =
    Spec.map (CommRingCat.ofHom E.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom (β).toRingHom)
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

/-- Restrict the semilinear compact-pair automorphism to the original
multiplicative local product. -/
theorem originalGeometryFibreInertia_preservesOpen (b : CompactPairAut j)
    (hb : b.affine.hom = Spec.map (CommRingCat.ofHom (α).toRingHom)) :
    ∃ b₀ : (originalLocalFourierProductCover n s).left ≅ (originalLocalFourierProductCover n s).left,
      b₀.hom ≫ fillingOpen n s = fillingOpen n s ≫ b.affine.hom := by
  let f := fillingOpen n s
  let l := (originalLocalFourierProductProperCommonOpenIso n s).hom
  let φ := Spec.map (CommRingCat.ofHom (β).toRingHom)
  have h₁ : f ≫ (curveIso).hom = l ≫ toAffine n (s : K) := by
    simp only [f, fillingOpen, Category.assoc, Iso.inv_hom_id, Category.comp_id, l]
  have h₂ : (f ≫ b.affine.hom) ≫ (curveIso).hom = l ≫ (toAffine n (s : K) ≫ φ) := by
    rw [Category.assoc, hb, semilinearConjugacy n s η σ hσ hη,
      ← Category.assoc, h₁, Category.assoc]
  have range_l {T : Scheme} (g : _ ⟶ T) : Set.range (l ≫ g) = Set.range g := by
    have hs : Function.Surjective l := l.homeomorph.surjective
    rw [show ⇑(l ≫ g) = g ∘ l from funext (Scheme.Hom.comp_apply l g),
      Set.range_comp, hs.range_eq, Set.image_univ]
  have hr : Set.range ((f ≫ b.affine.hom) ≫ (curveIso).hom) = Set.range (f ≫ (curveIso).hom) := by
    rw [h₂, h₁, range_l, range_l, preserveNonzeroX n s η σ hσ hη]
  have hh : Set.range (f ≫ b.affine.hom) = Set.range f := by
    change Set.range (((curveIso).hom) ∘ (f ≫ b.affine.hom)) =
      Set.range (((curveIso).hom) ∘ f) at hr
    rw [Set.range_comp, Set.range_comp] at hr
    exact Set.image_injective.mpr (curveIso).hom.homeomorph.injective hr
  let b₀ := IsOpenImmersion.isoOfRangeEq (f ≫ b.affine.hom) f hh
  exact ⟨b₀, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩

private abbrev overlapInputX := quadraticLocalCurveX n (s : K)

private theorem overlapInputImageIsUnit :
    IsUnit ((affineOverlapMap n (s : K)) ((β) (overlapInputX n s))) := by
  letI := (affineOverlapMap n (s : K)).toAlgebra
  letI : IsLocalization.Away (overlapInputX n s) (OverlapAlgebra n (s : K)) :=
    affineOverlapMap_localization n (s : K)
  have h : β (overlapInputX n s) =
      algebraMap K[X] B (C (↑(η ^ (a n * ((e n - 1) / 2))) : K)) * overlapInputX n s := by
    change β (algebraMap K[X] B X) = _
    rw [originalGeometryQuadraticRingAction_base, originalGeometryPolynomialAction_apply,
      Polynomial.map_X, X_comp, map_mul]
    rfl
  rw [h, map_mul]
  refine IsUnit.mul ?_ (IsLocalization.Away.algebraMap_isUnit (overlapInputX n s))
  exact ((η ^ (a n * ((e n - 1) / 2))).isUnit.map
    ((algebraMap K[X] B).comp Polynomial.C)).map (affineOverlapMap n (s : K))

/-- The exact semilinear ring action, localized at the invertible quadratic
coordinate on the original compactification's overlap. -/
def overlapInertiaRingMap : OverlapAlgebra n (s : K) →+* OverlapAlgebra n (s : K) := by
  letI := (affineOverlapMap n (s : K)).toAlgebra
  letI : IsLocalization.Away (overlapInputX n s) (OverlapAlgebra n (s : K)) :=
    affineOverlapMap_localization n (s : K)
  exact IsLocalization.Away.lift (overlapInputX n s)
    (g := (affineOverlapMap n (s : K)).comp (β).toRingHom)
    (overlapInputImageIsUnit n s η σ hσ hη)

theorem overlapInertiaRingMap_affine (x : B) :
    overlapInertiaRingMap n s η σ hσ hη (affineToOverlapAlg n (s : K) x) =
      affineToOverlapAlg n (s : K) ((β) x) := by
  letI := (affineOverlapMap n (s : K)).toAlgebra
  letI : IsLocalization.Away (overlapInputX n s) (OverlapAlgebra n (s : K)) :=
    affineOverlapMap_localization n (s : K)
  exact IsLocalization.Away.lift_eq (overlapInputX n s)
    (overlapInputImageIsUnit n s η σ hσ hη) x

/-- The localization on the common overlap is the canonical restriction of
the given compact-pair automorphism through the scheme charts. -/
theorem overlapInertiaRingMap_action (b : CompactPairAut j)
    (hb : b.affine.hom = Spec.map (CommRingCat.ofHom (α).toRingHom))
    (b₀ : (originalLocalFourierProductCover n s).left ≅ (originalLocalFourierProductCover n s).left)
    (h₀ : b₀.hom ≫ fillingOpen n s = fillingOpen n s ≫ b.affine.hom) :
    b₀.hom ≫ (originalLocalFourierProductProperCommonOpenIso n s).hom =
      (originalLocalFourierProductProperCommonOpenIso n s).hom ≫
        Spec.map (CommRingCat.ofHom (overlapInertiaRingMap n s η σ hσ hη)) := by
  let l := (originalLocalFourierProductProperCommonOpenIso n s).hom
  let t := Spec.map (CommRingCat.ofHom (overlapInertiaRingMap n s η σ hσ hη))
  let i := toAffine n (s : K)
  let φ := Spec.map (CommRingCat.ofHom (β).toRingHom)
  have hi : t ≫ i = i ≫ φ := by
    change Spec.map (CommRingCat.ofHom (overlapInertiaRingMap n s η σ hσ hη)) ≫
        Spec.map (CommRingCat.ofHom (affineOverlapMap n (s : K))) = _
    simp only [φ, i, toAffine, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact overlapInertiaRingMap_affine n s η σ hσ hη
  have hh : fillingOpen n s ≫ (curveIso).hom = l ≫ i := by
    simp only [l, i, fillingOpen, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono i).mp
  rw [Category.assoc, Category.assoc, hi, ← Category.assoc l, ← hh, ← Category.assoc,
    h₀, Category.assoc, hb, semilinearConjugacy n s η σ hσ hη, Category.assoc]

end Ree.FourierGrossStalk
