/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineCoordinateSwap
public import Ladic.ProjectiveLineGradedMapStructure

/-! The swap of the original two homogeneous coordinates is over the
original base ring. This is required to transport the second chart's
base-change square, rather than assume a projective-line base-change model. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem projectiveLineCoordinateSwapMorphism_over :
    projectiveLineCoordinateSwapMorphism R ≫ projectiveLineStructureMap R =
      projectiveLineStructureMap R := by
  have h := projectiveLineGradedMap_over (RingHom.id R)
    (projectiveLineCoordinateSwapGradedMap R)
    (projectiveLineCoordinateSwapGradedMap_admissible R)
    (fun c => MvPolynomial.rename_C Bool.not c)
  change projectiveLineCoordinateSwapMorphism R ≫ projectiveLineStructureMap R =
    projectiveLineStructureMap R ≫ Spec.map (CommRingCat.ofHom (RingHom.id R)) at h
  simp only [CommRingCat.ofHom_id, Spec.map_id] at h
  exact h.trans (Category.comp_id (projectiveLineStructureMap R))

end Ladic
