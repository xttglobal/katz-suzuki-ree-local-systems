/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineCoordinateSwap
public import Ladic.ProjectiveLineCoefficientMap

/-! The original coordinate swap commutes with the coefficient map. This
transports coefficient diagrams between the two affine charts; it does
not assume either Cartesian square. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R S : Type} [CommRing R] [CommRing S]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem projectiveLineMap_congr
    (f g : projectiveLineGrading R →+*ᵍ projectiveLineGrading S)
    (hf : HomogeneousIdeal.irrelevant (projectiveLineGrading S) ≤
      (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map f)
    (hg : HomogeneousIdeal.irrelevant (projectiveLineGrading S) ≤
      (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map g)
    (h : f = g) : Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

theorem projectiveLineCoordinateSwapGradedMap_coefficient (φ : R →+* S) :
    (projectiveLineCoefficientGradedMap φ).comp (projectiveLineCoordinateSwapGradedMap R) =
      (projectiveLineCoordinateSwapGradedMap S).comp
        (projectiveLineCoefficientGradedMap φ) := by
  apply GradedRingHom.ext
  intro p
  change MvPolynomial.map φ (MvPolynomial.rename Bool.not p) =
    MvPolynomial.rename Bool.not (MvPolynomial.map φ p)
  exact MvPolynomial.map_rename φ Bool.not p

theorem projectiveLineCoordinateSwapMorphism_coefficient (φ : R →+* S) :
    projectiveLineCoordinateSwapMorphism S ≫ projectiveLineCoefficientMorphism φ =
      projectiveLineCoefficientMorphism φ ≫ projectiveLineCoordinateSwapMorphism R := by
  change Proj.map (projectiveLineCoordinateSwapGradedMap S)
      (projectiveLineCoordinateSwapGradedMap_admissible S) ≫
      Proj.map (projectiveLineCoefficientGradedMap φ)
        (projectiveLineCoefficientGradedMap_admissible φ) =
    Proj.map (projectiveLineCoefficientGradedMap φ)
        (projectiveLineCoefficientGradedMap_admissible φ) ≫
      Proj.map (projectiveLineCoordinateSwapGradedMap R)
        (projectiveLineCoordinateSwapGradedMap_admissible R)
  rw [← Proj.map_comp, ← Proj.map_comp]
  exact projectiveLineMap_congr _ _ _ _
    (projectiveLineCoordinateSwapGradedMap_coefficient φ).symm

end Ladic
