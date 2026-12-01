/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineCoefficientPullback
public import Ladic.AffineLineCoefficientCohomology
public import Ladic.RelativeCompactificationWeaklyEtaleBaseChange

/-! Weakly etale coefficient base change for the original
projective-line compactification of the affine line. The ambient and
inclusion Cartesian squares are proved from the original charts. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R S : Type} [CommRing R] [CommRing S]

instance projectiveLineCoefficientMorphism_weaklyEtale
    (φ : R →+* S) [WeaklyEtale (Spec.map (CommRingCat.ofHom φ))] :
    WeaklyEtale (projectiveLineCoefficientMorphism φ) :=
  MorphismProperty.of_isPullback (projectiveLineCoefficientMorphism_isPullback φ).flip
    (inferInstance : WeaklyEtale (Spec.map (CommRingCat.ofHom φ)))

variable (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]

def affineLineCoefficientWeaklyEtaleBaseChangeIso
    (φ : R →+* S) [WeaklyEtale (Spec.map (CommRingCat.ofHom φ))] (degree : ℕ) :
    affineLineCoefficientCohomologyFunctor R E degree ⋙
        largeCoefficientPullback E (Spec.map (CommRingCat.ofHom φ)) ≅
      largeCoefficientPullback E (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) ⋙
        affineLineCoefficientCohomologyFunctor S E degree :=
  relativeCompactificationWeaklyEtaleBaseChangeIso E
    (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)))
    (Spec.map (CommRingCat.ofHom (Polynomial.C : S →+* Polynomial S)))
    (affineLineCompactification R) (affineLineCompactification S)
    (Spec.map (CommRingCat.ofHom φ))
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)))
    (projectiveLineCoefficientMorphism φ)
    (projectiveLineCoefficientMorphism_isPullback φ).flip
    (affineLineProjectiveInclusion_coefficientMap_isPullback φ) degree

end Ladic
