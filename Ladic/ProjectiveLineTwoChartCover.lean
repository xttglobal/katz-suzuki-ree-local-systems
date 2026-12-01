/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLine
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The original two homogeneous coordinates give an affine cover of the
projective line. The cover is constructed from the irrelevant ideal. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem projectiveLineIrrelevant_le_span_coordinates :
    (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Bool → MvPolynomial Bool R)) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le (projectiveLineGrading R)).mpr
  intro n hn p hp
  have hp' : p.IsHomogeneous n := hp
  have hmem : p ∈ MvPolynomial.idealOfVars Bool R ^ 1 := by
    apply (MvPolynomial.mem_pow_idealOfVars_iff 1 p).mpr
    intro d hd
    have he : d.degree = n := by
      simpa only [Finsupp.degree_apply] using
        (hp'.degree_eq_sum_deg_support hd).symm
    rw [he]
    exact hn
  apply (Submodule.mem_toAddSubmonoid
    (Ideal.span (Set.range (MvPolynomial.X : Bool → MvPolynomial Bool R))) p).mpr
  simpa only [pow_one, MvPolynomial.idealOfVars] using hmem

def projectiveLineTwoChartCover : (projectiveLine R).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (projectiveLineGrading R)
    (MvPolynomial.X : Bool → MvPolynomial Bool R)
    (m := fun _ => 1) (fun b => MvPolynomial.isHomogeneous_X R b)
    (fun _ => by decide) (projectiveLineIrrelevant_le_span_coordinates R)

theorem projectiveLineTwoChartCover_map (b : Bool) :
    (projectiveLineTwoChartCover R).f b =
      Proj.awayι (projectiveLineGrading R) (MvPolynomial.X b)
        (MvPolynomial.isHomogeneous_X R b) (by decide) := rfl

end Ladic
