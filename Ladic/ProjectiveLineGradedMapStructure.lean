/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineTwoChartCover
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! A graded coefficient morphism respecting constants preserves the
original projective-line structure map. The proof is on homogeneous
localizations. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R S : Type} [CommRing R] [CommRing S]
attribute [local instance] MvPolynomial.gradedAlgebra
private theorem projectiveLineGradedMap_away_constant (φ : R →+* S)
    (f : projectiveLineGrading R →+*ᵍ projectiveLineGrading S)
    (hc : ∀ c, f (MvPolynomial.C c) = MvPolynomial.C (φ c))
    (s : MvPolynomial Bool R) (c : R) :
    Away.map f s
        (fromZeroRingHom (projectiveLineGrading R) _ (projectiveLineConstant R c)) =
      fromZeroRingHom (projectiveLineGrading S) _ (projectiveLineConstant S (φ c)) := by
  change HomogeneousLocalization.map f _
      (HomogeneousLocalization.mk ⟨0, projectiveLineConstant R c, 1, _⟩) =
    HomogeneousLocalization.mk ⟨0, projectiveLineConstant S (φ c), 1, _⟩
  rw [HomogeneousLocalization.map_mk]
  congr 1
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · exact hc c
  · exact map_one _

private theorem specThreeCompositeSquare
    {A B C D E F : Type} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [CommRing E] [CommRing F]
    (a : A →+* B) (b : B →+* D) (c : D →+* F)
    (x : A →+* C) (y : C →+* E) (z : E →+* F)
    (h : c.comp (b.comp a) = z.comp (y.comp x)) :
    Spec.map (CommRingCat.ofHom c) ≫
        (Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom a)) =
      Spec.map (CommRingCat.ofHom z) ≫
        (Spec.map (CommRingCat.ofHom y) ≫ Spec.map (CommRingCat.ofHom x)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun k : A →+* F => Spec.map (CommRingCat.ofHom k)) h

private theorem projectiveLineGradedMap_away_over (φ : R →+* S)
    (f : projectiveLineGrading R →+*ᵍ projectiveLineGrading S)
    (hf : HomogeneousIdeal.irrelevant (projectiveLineGrading S) ≤
      (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map f)
    (hc : ∀ c, f (MvPolynomial.C c) = MvPolynomial.C (φ c))
    (i : ℕ) (hi : 0 < i) (s : MvPolynomial Bool R)
    (hs : s ∈ projectiveLineGrading R i) :
    Proj.awayι (projectiveLineGrading S) (f s)
        (f.map_mem hs) hi ≫
      (Proj.map f hf ≫ projectiveLineStructureMap R) =
    Proj.awayι (projectiveLineGrading S) (f s)
        (f.map_mem hs) hi ≫
      (projectiveLineStructureMap S ≫ Spec.map (CommRingCat.ofHom φ)) := by
  change Proj.awayι (projectiveLineGrading S) (f s) (f.map_mem hs) hi ≫
      (Proj.map f hf ≫ projectiveLineStructureMap R) =
    Proj.awayι (projectiveLineGrading S) (f s) (f.map_mem hs) hi ≫
      (projectiveLineStructureMap S ≫ Spec.map (CommRingCat.ofHom φ))
  rw [← Category.assoc, Proj.awayι_comp_map f hf hi s hs]
  unfold projectiveLineStructureMap
  simp only [Category.assoc]
  rw [Proj.awayι_toSpecZero_assoc (projectiveLineGrading R) s hs hi,
    Proj.awayι_toSpecZero_assoc (projectiveLineGrading S) (f s) (f.map_mem hs) hi]
  apply specThreeCompositeSquare (projectiveLineConstantEquiv R).toRingHom
    (fromZeroRingHom (projectiveLineGrading R) (Submonoid.powers s))
    (Away.map f s) φ (projectiveLineConstantEquiv S).toRingHom
    (fromZeroRingHom (projectiveLineGrading S) (Submonoid.powers (f s)))
  apply RingHom.ext
  intro c
  exact projectiveLineGradedMap_away_constant φ f hc s c

theorem projectiveLineGradedMap_over (φ : R →+* S)
    (f : projectiveLineGrading R →+*ᵍ projectiveLineGrading S)
    (hf : HomogeneousIdeal.irrelevant (projectiveLineGrading S) ≤
      (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map f)
    (hc : ∀ c, f (MvPolynomial.C c) = MvPolynomial.C (φ c)) :
    Proj.map f hf ≫ projectiveLineStructureMap R =
      projectiveLineStructureMap S ≫ Spec.map (CommRingCat.ofHom φ) := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  let a : (i : ℕ+) × ↥(projectiveLineGrading R i) := s
  change Proj.awayι (projectiveLineGrading S) (f a.2)
      (f.map_mem a.2.2) a.1.2 ≫
        (Proj.map f hf ≫ projectiveLineStructureMap R) =
    Proj.awayι (projectiveLineGrading S) (f a.2)
      (f.map_mem a.2.2) a.1.2 ≫
        (projectiveLineStructureMap S ≫ Spec.map (CommRingCat.ofHom φ))
  exact projectiveLineGradedMap_away_over φ f hf hc a.1 a.1.2 a.2 a.2.2

end Ladic
