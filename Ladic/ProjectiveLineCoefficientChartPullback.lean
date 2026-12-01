/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineCoefficientChart
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! The original affine integration chart pulls back under the projective
coefficient morphism. Its image is the homogeneous basic open, and the preimage
is computed from the Proj morphism. This proves the chart square, leaving the
full projective structure square separate.
-/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R S : Type} [CommRing R] [CommRing S]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem affineLineProjectiveInclusion_opensRange (R : Type) [CommRing R] :
    (affineLineProjectiveInclusion R).opensRange =
      Proj.basicOpen (projectiveLineGrading R) (MvPolynomial.X false) := by
  unfold affineLineProjectiveInclusion
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

theorem affineLineProjectiveInclusion_coefficientMap_isPullback (φ : R →+* S) :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)))
      (affineLineProjectiveInclusion S) (affineLineProjectiveInclusion R)
      (projectiveLineCoefficientMorphism φ) := by
  apply IsOpenImmersion.isPullback _ _ _ _
    (affineLineProjectiveInclusion_coefficientMap φ).symm
  rw [affineLineProjectiveInclusion_opensRange,
    affineLineProjectiveInclusion_opensRange]
  change Proj.map (projectiveLineCoefficientGradedMap φ)
      (projectiveLineCoefficientGradedMap_admissible φ) ⁻¹ᵁ
      Proj.basicOpen (projectiveLineGrading R) (MvPolynomial.X false) = _
  rw [Proj.map_preimage_basicOpen, projectiveLineCoefficientGradedMap_false]

end Ladic
