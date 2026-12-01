/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineTwoChartCover
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! The coefficient map on the original projective-line Proj model. Its
admissibility and scalar square are proved from the original homogeneous
coordinates and constants. A Cartesian base-change assertion requires
the separate affine-chart comparison. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R S : Type} [CommRing R] [CommRing S]
attribute [local instance] MvPolynomial.gradedAlgebra

def projectiveLineCoefficientGradedMap (φ : R →+* S) :
    projectiveLineGrading R →+*ᵍ projectiveLineGrading S where
  toRingHom := MvPolynomial.map φ
  map_mem := by
    intro n p hp
    change p.IsHomogeneous n at hp
    change (MvPolynomial.map φ p).IsHomogeneous n
    exact hp.map φ

theorem projectiveLineCoefficientGradedMap_admissible (φ : R →+* S) :
    HomogeneousIdeal.irrelevant (projectiveLineGrading S) ≤
      (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map
        (projectiveLineCoefficientGradedMap φ) := by
  apply _root_.toIdeal_le_toIdeal_iff.mp
  apply (projectiveLineIrrelevant_le_span_coordinates S).trans
  apply Ideal.span_le.mpr
  rintro _ ⟨b, rfl⟩
  change MvPolynomial.X b ∈
    ((HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map
      (projectiveLineCoefficientGradedMap φ)).toIdeal
  rw [HomogeneousIdeal.toIdeal_map]
  have hx : MvPolynomial.X b ∈
      (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem (projectiveLineGrading R)
      (by decide : 0 < (1 : ℕ)) (MvPolynomial.isHomogeneous_X R b)
  have hm : projectiveLineCoefficientGradedMap φ (MvPolynomial.X b) ∈
      Ideal.map (projectiveLineCoefficientGradedMap φ)
        (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).toIdeal :=
    Ideal.mem_map_of_mem (projectiveLineCoefficientGradedMap φ) hx
  have hX : projectiveLineCoefficientGradedMap φ (MvPolynomial.X b) =
      MvPolynomial.X b := by
    change MvPolynomial.map φ (MvPolynomial.X b) = MvPolynomial.X b
    exact MvPolynomial.map_X φ b
  rw [hX] at hm
  exact hm

def projectiveLineCoefficientMorphism (φ : R →+* S) :
    projectiveLine S ⟶ projectiveLine R :=
  Proj.map (projectiveLineCoefficientGradedMap φ)
    (projectiveLineCoefficientGradedMap_admissible φ)

private theorem projectiveLineCoefficient_away_constant (φ : R →+* S)
    (s : MvPolynomial Bool R) (c : R) :
    Away.map (projectiveLineCoefficientGradedMap φ) s
        (fromZeroRingHom (projectiveLineGrading R) _ (projectiveLineConstant R c)) =
      fromZeroRingHom (projectiveLineGrading S) _ (projectiveLineConstant S (φ c)) := by
  change HomogeneousLocalization.map (projectiveLineCoefficientGradedMap φ) _
      (HomogeneousLocalization.mk ⟨0, projectiveLineConstant R c, 1, _⟩) =
    HomogeneousLocalization.mk ⟨0, projectiveLineConstant S (φ c), 1, _⟩
  rw [HomogeneousLocalization.map_mk]
  congr 1
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · exact MvPolynomial.map_C φ c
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

private theorem projectiveLineCoefficient_away_over (φ : R →+* S)
    (i : ℕ) (hi : 0 < i) (s : MvPolynomial Bool R)
    (hs : s ∈ projectiveLineGrading R i) :
    Proj.awayι (projectiveLineGrading S) (projectiveLineCoefficientGradedMap φ s)
        ((projectiveLineCoefficientGradedMap φ).map_mem hs) hi ≫
      (projectiveLineCoefficientMorphism φ ≫ projectiveLineStructureMap R) =
    Proj.awayι (projectiveLineGrading S) (projectiveLineCoefficientGradedMap φ s)
        ((projectiveLineCoefficientGradedMap φ).map_mem hs) hi ≫
      (projectiveLineStructureMap S ≫ Spec.map (CommRingCat.ofHom φ)) := by
  let f := projectiveLineCoefficientGradedMap φ
  let hf := projectiveLineCoefficientGradedMap_admissible φ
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
  exact projectiveLineCoefficient_away_constant φ s c

theorem projectiveLineCoefficientMorphism_over (φ : R →+* S) :
    projectiveLineCoefficientMorphism φ ≫ projectiveLineStructureMap R =
      projectiveLineStructureMap S ≫ Spec.map (CommRingCat.ofHom φ) := by
  let f := projectiveLineCoefficientGradedMap φ
  let hf := projectiveLineCoefficientGradedMap_admissible φ
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  let a : (i : ℕ+) × ↥(projectiveLineGrading R i) := s
  change Proj.awayι (projectiveLineGrading S) (f a.2)
      (f.map_mem a.2.2) a.1.2 ≫
        (projectiveLineCoefficientMorphism φ ≫ projectiveLineStructureMap R) =
    Proj.awayι (projectiveLineGrading S) (f a.2)
      (f.map_mem a.2.2) a.1.2 ≫
        (projectiveLineStructureMap S ≫ Spec.map (CommRingCat.ofHom φ))
  exact projectiveLineCoefficient_away_over φ a.1 a.1.2 a.2 a.2.2

end Ladic
