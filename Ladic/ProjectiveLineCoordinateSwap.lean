/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineTwoChartCover
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! The involution exchanging the two original homogeneous coordinates.
This transports the complementary integration chart. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

def projectiveLineCoordinateSwapGradedMap :
    projectiveLineGrading R →+*ᵍ projectiveLineGrading R where
  toRingHom := (MvPolynomial.rename Bool.not).toRingHom
  map_mem := by
    intro n p hp
    change p.IsHomogeneous n at hp
    change (MvPolynomial.rename Bool.not p).IsHomogeneous n
    exact hp.rename_isHomogeneous

theorem projectiveLineCoordinateSwapGradedMap_comp :
    (projectiveLineCoordinateSwapGradedMap R).comp
        (projectiveLineCoordinateSwapGradedMap R) =
      GradedRingHom.id (projectiveLineGrading R) := by
  apply GradedRingHom.ext
  intro p
  change MvPolynomial.rename Bool.not (MvPolynomial.rename Bool.not p) = p
  rw [MvPolynomial.rename_rename]
  have hn : Bool.not ∘ Bool.not = id := by
    funext b
    cases b <;> rfl
  rw [hn, MvPolynomial.rename_id_apply]

theorem projectiveLineCoordinateSwapGradedMap_admissible :
    HomogeneousIdeal.irrelevant (projectiveLineGrading R) ≤
      (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map
        (projectiveLineCoordinateSwapGradedMap R) := by
  apply _root_.toIdeal_le_toIdeal_iff.mp
  apply (projectiveLineIrrelevant_le_span_coordinates R).trans
  apply Ideal.span_le.mpr
  rintro _ ⟨b, rfl⟩
  change MvPolynomial.X b ∈
    ((HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map
      (projectiveLineCoordinateSwapGradedMap R)).toIdeal
  rw [HomogeneousIdeal.toIdeal_map]
  have hx : MvPolynomial.X (Bool.not b) ∈
      (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem (projectiveLineGrading R)
      (by decide : 0 < (1 : ℕ)) (MvPolynomial.isHomogeneous_X R (Bool.not b))
  have hm : projectiveLineCoordinateSwapGradedMap R (MvPolynomial.X (Bool.not b)) ∈
      Ideal.map (projectiveLineCoordinateSwapGradedMap R)
        (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).toIdeal :=
    Ideal.mem_map_of_mem (projectiveLineCoordinateSwapGradedMap R) hx
  have he : projectiveLineCoordinateSwapGradedMap R
      (MvPolynomial.X (Bool.not b)) = MvPolynomial.X b := by
    change MvPolynomial.rename Bool.not (MvPolynomial.X (Bool.not b)) = MvPolynomial.X b
    rw [MvPolynomial.rename_X]
    cases b <;> rfl
  rw [he] at hm
  exact hm

def projectiveLineCoordinateSwapMorphism : projectiveLine R ⟶ projectiveLine R :=
  Proj.map (projectiveLineCoordinateSwapGradedMap R)
    (projectiveLineCoordinateSwapGradedMap_admissible R)

theorem projectiveLineCoordinateSwapMorphism_comp :
    projectiveLineCoordinateSwapMorphism R ≫ projectiveLineCoordinateSwapMorphism R =
      𝟙 (projectiveLine R) := by
  change Proj.map (projectiveLineCoordinateSwapGradedMap R)
      (projectiveLineCoordinateSwapGradedMap_admissible R) ≫
    Proj.map (projectiveLineCoordinateSwapGradedMap R)
      (projectiveLineCoordinateSwapGradedMap_admissible R) = 𝟙 (projectiveLine R)
  rw [← Proj.map_comp]
  simp only [projectiveLineCoordinateSwapGradedMap_comp]
  exact Proj.map_id

def projectiveLineCoordinateSwapIso : projectiveLine R ≅ projectiveLine R where
  hom := projectiveLineCoordinateSwapMorphism R
  inv := projectiveLineCoordinateSwapMorphism R
  hom_inv_id := projectiveLineCoordinateSwapMorphism_comp R
  inv_hom_id := projectiveLineCoordinateSwapMorphism_comp R

end Ladic
