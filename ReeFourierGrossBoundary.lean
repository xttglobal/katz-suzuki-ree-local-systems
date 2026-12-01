/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossStalk
import ReeFourierGrossCubic
import Ree.OriginalFourierProperCommonOpenNativeGeometry

/-! The omitted fibre of the local product torsor is the finite affine
zero scheme. Its closed immersion is pointwise fixed by the quadratic
deck involution. The chosen compactification is the same one as the
geometric chart comparison. -/

noncomputable section
namespace Ree.FourierGrossStalk
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization Ree.InfinityChart Ree.LaurentTower
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 230000

variable {K : Type} [Field K] [CharP K 3] (n : ℕ) (s : Kˣ)

private abbrev e := originalGeometryFibreAffineIso n (s : K) s.ne_zero
private abbrev j := originalGeometryFibreOpen n (s : K) s.ne_zero
private abbrev p := gluedStructure n (s : K) s.ne_zero
private abbrev loc := originalLocalFourierProductProperCommonOpenIso n s
private abbrev z := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ K
  (properAffineZeroIdeal n (s : K))).toRingHom)

/-- The open (W\ne 0) inside the full local product cover. -/
def fillingOpen : (originalLocalFourierProductCover n s).left ⟶
    Spec (.of (OriginalLocalFourierProductAlgebra n (s : K))) :=
  (loc n s).hom ≫ toAffine n (s : K) ≫ (e n s).inv

instance fillingOpen_isOpen : IsOpenImmersion (fillingOpen n s) := by
  unfold fillingOpen
  infer_instance

private theorem fillingOpen_proper : fillingOpen n s ≫ j n s =
    (loc n s).hom ≫ toAffine n (s : K) ≫ affineInclusion n (s : K) s.ne_zero := by
  simp only [fillingOpen, j, originalGeometryFibreOpen, Category.assoc, Iso.inv_hom_id_assoc]

theorem fillingOpen_structure : fillingOpen n s ≫ j n s ≫ p n s =
    (originalLocalFourierProductCover n s).hom ≫ localStructure K := by
  let r := Spec.map (CommRingCat.ofHom (originalFourierProperOverlapQuotientRingHom n s))
  have structureOfOverlap : toAffine n (s : K) ≫ quadraticLocalCurveStructure n (s : K) =
      r ≫ localStructure K := by
    unfold toAffine quadraticLocalCurveStructure quadraticLocalCurveProjection
    change Spec.map (CommRingCat.ofHom (affineOverlapMap n (s : K))) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap K[X] (QuadraticLocalCurveAlgebra n (s : K)))) ≫
          Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))) = _
    simp only [r, localStructure, ← Spec.map_comp, ← CommRingCat.ofHom_comp, affineOverlapMap_constants]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change algebraMap (LaurentPolynomial K) (OverlapAlgebra n (s : K)) (LaurentPolynomial.C x) =
      algebraMap (LaurentPolynomial K) (OverlapAlgebra n (s : K))
        (LaurentPolynomial.invert (originalLocalFourierQuadraticLaurentMap s (LaurentPolynomial.C x)))
    rw [originalLocalFourierQuadraticLaurentMap_C, LaurentPolynomial.invert_C]
  rw [← Category.assoc (fillingOpen n s), fillingOpen_proper]
  simp only [Category.assoc, p, affineInclusion_structure]
  rw [structureOfOverlap, ← Category.assoc, fourierGrossProductCommonOpen_projection]

/-- The deck automorphism of the multiplicative local product. The
inverse pro-étale action is the forward coordinate translation. -/
def fillingDeck (d : OriginalFourierCoverGroup) :
    (originalLocalFourierProductCover n s).left ≅ (originalLocalFourierProductCover n s).left :=
  ((Scheme.ProEt.forget (Spec (.of (LaurentPolynomial K)))) ⋙ Over.forget _).mapIso
    (originalLocalFourierProductCoverAction n s d).symm

private theorem cancelOpenSquare {U V P : Scheme} {f : U ⟶ V} {j : V ⟶ P} [Mono j]
    {g : U ⟶ P} {a : U ⟶ U} {b : V ⟶ V} {c : P ⟶ P}
    (hfg : f ≫ j = g) (hbc : b ≫ j = j ≫ c)
    (h : a ≫ g = g ≫ c) : a ≫ f = f ≫ b := by
  apply (cancel_mono j).mp
  rw [Category.assoc, hfg, h, Category.assoc, hbc, ← Category.assoc, hfg]

theorem fillingDeck_hom (d : OriginalFourierCoverGroup) :
    (fillingDeck n s d).hom = (originalLocalFourierProductCoverAction n s d).inv.left := rfl

/-- A deck transformation lies over the identity of the geometric point,
including when that point's field has automorphisms over the parameter. -/
theorem fillingDeck_overPoint (d : OriginalFourierCoverGroup) :
    (fillingDeck n s d).hom ≫ fillingOpen n s ≫ j n s ≫ p n s =
      fillingOpen n s ≫ j n s ≫ p n s := by
  rw [fillingOpen_structure, fillingDeck_hom, ← Category.assoc]
  exact congrArg (fun f => f ≫ localStructure K)
    (show (originalLocalFourierProductCoverAction n s d).inv.left ≫
      (originalLocalFourierProductCover n s).hom = _ from
        (originalLocalFourierProductCoverAction n s d).inv.w)

set_option maxHeartbeats 2400000 in
theorem fillingOpen_sign : (fillingDeck n s sign).hom ≫ fillingOpen n s =
    fillingOpen n s ≫ (originalGeometryFibreQuadraticDeck n (s : K) s.ne_zero).affine.hom := by
  let b := originalGeometryFibreQuadraticDeck n (s : K) s.ne_zero
  apply cancelOpenSquare (fillingOpen_proper n s) b.square
  have h₁ := originalLocalFourierProductProperCommonOpenIso_nativeSign n s
  have h₂ := originalFourierProperCommonOpen_reflection n s
  let i := originalFourierProperNativeCommonOpenInclusion n (s : K) s.ne_zero
  let r := Spec.map (CommRingCat.ofHom (overlapReflection n (s : K) s.ne_zero).toRingHom)
  have hC : r ≫ i = i ≫ b.proper.hom := h₂
  have hD : (fillingDeck n s sign).hom ≫ (loc n s).hom = (loc n s).hom ≫ r :=
    (congrArg (· ≫ (loc n s).hom) (fillingDeck_hom n s sign)).trans h₁
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) hD).trans
    ((Category.assoc _ _ _).trans ((congrArg ((loc n s).hom ≫ ·) hC).trans
      (Category.assoc _ _ _).symm)))

set_option maxHeartbeats 2400000 in
theorem fillingOpen_cubic : (fillingDeck n s cubic).hom ≫ fillingOpen n s =
    fillingOpen n s ≫ (originalGeometryFibreCubicDeck n (s : K) s.ne_zero 1).affine.hom := by
  let d : ZMod 3 := 1
  let S := primeASCoverTranslation 3 (oppositePhase n (s : K)) (Multiplicative.ofAdd d)
  let T := specIso (quadraticLocalCurveCubicAction n (s : K) (Multiplicative.ofAdd d))
  let b := originalGeometryFibreCubicDeck n (s : K) s.ne_zero d
  let i := toAffine n (s : K)
  let j₀ := affineInclusion n (s : K) s.ne_zero
  have h₁ : S ≫ i = i ≫ T.hom := fourierGrossOverlap_cubic_affine n s (Multiplicative.ofAdd d)
  have h₂ : T.hom ≫ j₀ = j₀ ≫ b.proper.hom := (globalCubicIso_affine n (s : K) s.ne_zero d).symm
  have h₃ : S ≫ (i ≫ j₀) = (i ≫ j₀) ≫ b.proper.hom := by
    rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]
  apply cancelOpenSquare (fillingOpen_proper n s) b.square
  have hD : (fillingDeck n s cubic).hom ≫ (loc n s).hom = (loc n s).hom ≫ S :=
    (congrArg (· ≫ (loc n s).hom) (fillingDeck_hom n s cubic)).trans
      (fourierGrossCommonOpen_cubic n s (Multiplicative.ofAdd d))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (i ≫ j₀)) hD).trans
    ((Category.assoc _ _ _).trans ((congrArg ((loc n s).hom ≫ ·) h₃).trans
      (Category.assoc _ _ _).symm)))

/-- The closed zero scheme embedded in the full local product. -/
def zeroBoundary : Spec (.of (ProperAffineZeroAlgebra n (s : K))) ⟶
    Spec (.of (OriginalLocalFourierProductAlgebra n (s : K))) :=
  z n s ≫ (e n s).inv

instance zeroBoundary_closed : IsClosedImmersion (zeroBoundary n s) := by
  unfold zeroBoundary
  haveI : IsClosedImmersion (z n s) := IsClosedImmersion.spec_of_surjective _
    (Ideal.Quotient.mkₐ_surjective K (properAffineZeroIdeal n (s : K)))
  infer_instance

private theorem range_filling {A B C D E : Type*} (f : A → B) (i : C → B)
    (e : B → D) (v : E → C) (he : Function.Bijective e) (hv : Function.Surjective v)
    (hf : Set.range f = (Set.range i)ᶜ) :
    Set.range (e ∘ f) = (Set.range (e ∘ i ∘ v))ᶜ := by
  rw [Set.range_comp, Set.range_comp, Set.range_comp, hv.range_eq, Set.image_univ,
    hf, Set.image_compl_eq he]

theorem zeroBoundary_range : Set.range (zeroBoundary n s) = (Set.range (fillingOpen n s))ᶜ := by
  have he : Function.Bijective (e n s).inv := (e n s).inv.homeomorph.bijective
  have hloc : Function.Surjective (loc n s).hom := (loc n s).hom.homeomorph.surjective
  have hz : ((zeroBoundary n s) : _ → _) = (e n s).inv ∘ (z n s) := by
    funext x
    exact Scheme.Hom.comp_apply _ _ _
  have hi : ((fillingOpen n s) : _ → _) = (e n s).inv ∘ (toAffine n (s : K)) ∘ (loc n s).hom := by
    funext x
    simp only [fillingOpen, Scheme.Hom.comp_apply, Function.comp_apply]
  rw [hz, hi]
  exact range_filling _ _ _ _ he hloc (properAffineZero_range_eq_overlap_compl n (s : K))

private theorem zeroBoundary_proper :
    zeroBoundary n s ≫ j n s = properAffineZeroInclusion n (s : K) s.ne_zero := by
  simp only [zeroBoundary, j, originalGeometryFibreOpen, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem zeroBoundary_finite : IsFinite (zeroBoundary n s ≫ j n s ≫ p n s) := by
  rw [← Category.assoc, zeroBoundary_proper]
  have he : properAffineZeroInclusion n (s : K) s.ne_zero ≫ p n s =
      Spec.map (CommRingCat.ofHom (algebraMap K (ProperAffineZeroAlgebra n (s : K)))) := by
    unfold properAffineZeroInclusion
    simp only [Category.assoc, p, affineInclusion_structure]
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (properAffineZeroIdeal n (s : K)))) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap K[X] (QuadraticLocalCurveAlgebra n (s : K)))) ≫
          Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))) = _
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Ideal.Quotient.mk _ (algebraMap K[X] _ (Polynomial.C x)) = _
    rw [show algebraMap K[X] (QuadraticLocalCurveAlgebra n (s : K)) (Polynomial.C x) =
      algebraMap K (QuadraticLocalCurveAlgebra n (s : K)) x from
        (IsScalarTower.algebraMap_apply K K[X] _ x).symm]
    exact (Ideal.Quotient.mkₐ K _).commutes x
  rw [he]
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

theorem zeroBoundary_fixed : zeroBoundary n s ≫ (originalGeometryFibreQuadraticDeck n (s : K) s.ne_zero).affine.hom =
    zeroBoundary n s := by
  apply (cancel_mono (j n s)).mp
  simp only [Category.assoc, (originalGeometryFibreQuadraticDeck n (s : K) s.ne_zero).square,
    ← Category.assoc (zeroBoundary n s), zeroBoundary_proper]
  exact properAffineZeroInclusion_reflection n (s : K) s.ne_zero

end Ree.FourierGrossStalk
