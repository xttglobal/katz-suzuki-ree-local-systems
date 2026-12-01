/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLinePolynomialChartCover
public import Ladic.ProjectiveLineCoordinateSwapNaturality
public import Ladic.SchemeChartStructurePullback
public import Ladic.AffineLineBaseChange

/-! Base change of the original projective line. Both polynomial charts
are compared by the coefficient map and coordinate involution; the global
Cartesian square follows from the open cover. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R S : Type} [CommRing R] [CommRing S]

 theorem projectiveLinePolynomialChart_coefficientMap (φ : R →+* S) (b : Bool) :
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫
        projectiveLinePolynomialChart R b =
      projectiveLinePolynomialChart S b ≫ projectiveLineCoefficientMorphism φ := by
  cases b
  · exact affineLineProjectiveInclusion_coefficientMap φ
  · change _ ≫ (affineLineProjectiveInclusion R ≫ projectiveLineCoordinateSwapMorphism R) =
      (affineLineProjectiveInclusion S ≫ projectiveLineCoordinateSwapMorphism S) ≫ _
    rw [← Category.assoc, affineLineProjectiveInclusion_coefficientMap,
      Category.assoc, Category.assoc, projectiveLineCoordinateSwapMorphism_coefficient]

 theorem projectiveLinePolynomialChart_coefficientMap_isPullback (φ : R →+* S) (b : Bool) :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)))
      (projectiveLinePolynomialChart S b) (projectiveLinePolynomialChart R b)
      (projectiveLineCoefficientMorphism φ) := by
  cases b
  · exact affineLineProjectiveInclusion_coefficientMap_isPullback φ
  · apply (affineLineProjectiveInclusion_coefficientMap_isPullback φ).of_iso
      (Iso.refl _) (Iso.refl _) (projectiveLineCoordinateSwapIso S)
      (projectiveLineCoordinateSwapIso R)
    · simp
    · change affineLineProjectiveInclusion S ≫ projectiveLineCoordinateSwapMorphism S =
        𝟙 _ ≫ (affineLineProjectiveInclusion S ≫ projectiveLineCoordinateSwapMorphism S)
      rw [Category.id_comp]
    · change affineLineProjectiveInclusion R ≫ projectiveLineCoordinateSwapMorphism R =
        𝟙 _ ≫ (affineLineProjectiveInclusion R ≫ projectiveLineCoordinateSwapMorphism R)
      rw [Category.id_comp]
    · exact (projectiveLineCoordinateSwapMorphism_coefficient φ).symm

 theorem projectiveLineCoefficientMorphism_isPullback (φ : R →+* S) :
    IsPullback (projectiveLineCoefficientMorphism φ) (projectiveLineStructureMap S)
      (projectiveLineStructureMap R) (Spec.map (CommRingCat.ofHom φ)) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (projectiveLinePolynomialChartCover R)
  intro b
  change IsPullback (pullback.snd (projectiveLineCoefficientMorphism φ)
      (projectiveLinePolynomialChart R b))
    (pullback.fst (projectiveLineCoefficientMorphism φ)
      (projectiveLinePolynomialChart R b) ≫ projectiveLineStructureMap S)
    (projectiveLinePolynomialChart R b ≫ projectiveLineStructureMap R)
    (Spec.map (CommRingCat.ofHom φ))
  exact schemeChartStructurePullback
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)))
    (projectiveLinePolynomialChart S b) (projectiveLinePolynomialChart R b)
    (projectiveLineCoefficientMorphism φ) (projectiveLineStructureMap S)
    (projectiveLineStructureMap R) (Spec.map (CommRingCat.ofHom φ))
    (Spec.map (CommRingCat.ofHom (Polynomial.C : S →+* Polynomial S)))
    (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)))
    (projectiveLinePolynomialChart_over S b) (projectiveLinePolynomialChart_over R b)
    (projectiveLinePolynomialChart_coefficientMap_isPullback φ b)
    (affineLineBaseChange_isPullback φ)

end Ladic
