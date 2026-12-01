/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineCoordinateSwapStructure
public import Ladic.ProjectiveLineCoefficientChartPullback

/-! The two polynomial charts of the original projective line. The second
is the original chart followed by the coordinate involution. Covering is
proved using the irrelevant-ideal two-chart cover. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

instance projectiveLineCoordinateSwapMorphism_isIso :
    IsIso (projectiveLineCoordinateSwapMorphism R) :=
  inferInstanceAs (IsIso (projectiveLineCoordinateSwapIso R).hom)

def projectiveLinePolynomialChart (b : Bool) :
    Spec (.of (Polynomial R)) ⟶ projectiveLine R :=
  if b then affineLineProjectiveInclusion R ≫ projectiveLineCoordinateSwapMorphism R
    else affineLineProjectiveInclusion R

instance projectiveLinePolynomialChart_isOpenImmersion (b : Bool) :
    IsOpenImmersion (projectiveLinePolynomialChart R b) := by
  cases b <;> dsimp [projectiveLinePolynomialChart] <;> infer_instance

theorem projectiveLinePolynomialChart_over (b : Bool) :
    projectiveLinePolynomialChart R b ≫ projectiveLineStructureMap R =
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) := by
  cases b
  · exact affineLineProjectiveInclusion_over R
  · change (affineLineProjectiveInclusion R ≫ projectiveLineCoordinateSwapMorphism R) ≫ _ = _
    rw [Category.assoc, projectiveLineCoordinateSwapMorphism_over,
      affineLineProjectiveInclusion_over]

theorem projectiveLinePolynomialChart_opensRange (b : Bool) :
    (projectiveLinePolynomialChart R b).opensRange =
      Proj.basicOpen (projectiveLineGrading R) (MvPolynomial.X b) := by
  cases b
  · exact affineLineProjectiveInclusion_opensRange R
  · change (affineLineProjectiveInclusion R ≫ projectiveLineCoordinateSwapMorphism R).opensRange = _
    rw [Scheme.Hom.opensRange_comp, affineLineProjectiveInclusion_opensRange]
    change (projectiveLineCoordinateSwapIso R).inv ''ᵁ
      Proj.basicOpen (projectiveLineGrading R) (MvPolynomial.X false) = _
    rw [Scheme.Hom.inv_image]
    change Proj.map (projectiveLineCoordinateSwapGradedMap R)
      (projectiveLineCoordinateSwapGradedMap_admissible R) ⁻¹ᵁ
        Proj.basicOpen (projectiveLineGrading R) (MvPolynomial.X false) = _
    rw [Proj.map_preimage_basicOpen]
    change Proj.basicOpen (projectiveLineGrading R)
      (MvPolynomial.rename Bool.not (MvPolynomial.X false)) = _
    rw [MvPolynomial.rename_X]
    rfl

def projectiveLinePolynomialChartCover : (projectiveLine R).OpenCover where
  I₀ := Bool
  X _ := Spec (.of (Polynomial R))
  f := projectiveLinePolynomialChart R
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun b => inferInstance⟩
    intro x
    obtain ⟨b, y, hy⟩ := (projectiveLineTwoChartCover R).openCover.exists_eq x
    let k : Bool := b
    refine ⟨k, ?_⟩
    change x ∈ (projectiveLinePolynomialChart R k).opensRange
    rw [projectiveLinePolynomialChart_opensRange]
    have h : x ∈ Set.range ((projectiveLineTwoChartCover R).f k) := ⟨y, hy⟩
    have he : Set.range ((projectiveLineTwoChartCover R).f k) =
        Set.range (Proj.awayι (projectiveLineGrading R) (MvPolynomial.X k)
          (MvPolynomial.isHomogeneous_X R k) (by decide)) :=
      congrArg (fun f : Spec ((projectiveLineTwoChartCover R).X k) ⟶ projectiveLine R =>
        Set.range f) (projectiveLineTwoChartCover_map R k)
    have h' : x ∈ Set.range (Proj.awayι (projectiveLineGrading R) (MvPolynomial.X k)
        (MvPolynomial.isHomogeneous_X R k) (by decide)) := by
      rw [← he]
      exact h
    have ha : x ∈ (Proj.awayι (projectiveLineGrading R) (MvPolynomial.X k)
        (MvPolynomial.isHomogeneous_X R k) (by decide)).opensRange :=
      Scheme.Hom.mem_opensRange.mpr h'
    simpa only [Proj.opensRange_awayι] using ha

end Ladic
