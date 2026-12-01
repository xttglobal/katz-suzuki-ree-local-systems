/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLine
public import Ladic.HomogeneousEvaluation

@[expose] public section

/-! The affine chart X0 != 0 in the concrete projective line. -/
open CategoryTheory AlgebraicGeometry
open HomogeneousLocalization
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev ProjectiveLineChartRing :=
  Away (projectiveLineGrading R) (MvPolynomial.X false)

noncomputable def projectiveLineChartConstant : R →+* ProjectiveLineChartRing R :=
  (fromZeroRingHom (projectiveLineGrading R) _).comp (projectiveLineConstant R)

noncomputable def projectiveLineChartCoordinate : ProjectiveLineChartRing R :=
  Away.mk _ (MvPolynomial.isHomogeneous_X R false) 1 (MvPolynomial.X true)
    (by simpa using MvPolynomial.isHomogeneous_X R true)

noncomputable def projectiveLineChartFromPolynomial : Polynomial R →+* ProjectiveLineChartRing R :=
  Polynomial.eval₂RingHom (projectiveLineChartConstant R) (projectiveLineChartCoordinate R)

noncomputable def projectiveLineDehomogenize : MvPolynomial Bool R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun b => if b then Polynomial.X else 1)

noncomputable def projectiveLineChartToPolynomial : ProjectiveLineChartRing R →+* Polynomial R :=
  (Localization.awayLift (projectiveLineDehomogenize R) (MvPolynomial.X false)
    (by simp [projectiveLineDehomogenize])).comp (algebraMap _ _)

theorem projectiveLineChartToPolynomial_mk (n : ℕ) (p : MvPolynomial Bool R)
    (hp : p ∈ projectiveLineGrading R (n • 1)) :
    projectiveLineChartToPolynomial R (Away.mk _ (MvPolynomial.isHomogeneous_X R false) n p hp) =
      projectiveLineDehomogenize R p := by
  change Localization.awayLift (projectiveLineDehomogenize R) (MvPolynomial.X false)
    (by simp [projectiveLineDehomogenize])
      (Localization.mk p ⟨MvPolynomial.X false ^ n, n, rfl⟩) = _
  simpa using Localization.awayLift_mk (projectiveLineDehomogenize R) (MvPolynomial.X false)
    p 1 (by simp [projectiveLineDehomogenize]) n

@[simp] theorem projectiveLineChartToPolynomial_coordinate :
    projectiveLineChartToPolynomial R (projectiveLineChartCoordinate R) = Polynomial.X := by
  rw [projectiveLineChartCoordinate, projectiveLineChartToPolynomial_mk]
  simp [projectiveLineDehomogenize]

@[simp] theorem projectiveLineChartToPolynomial_constant (r : R) :
    projectiveLineChartToPolynomial R (projectiveLineChartConstant R r) = Polynomial.C r := by
  change projectiveLineChartToPolynomial R
    (Away.mk _ (MvPolynomial.isHomogeneous_X R false) 0 (MvPolynomial.C r) _) = _
  rw [projectiveLineChartToPolynomial_mk]
  simp [projectiveLineDehomogenize]

theorem projectiveLineChartToPolynomial_comp_from :
    (projectiveLineChartToPolynomial R).comp (projectiveLineChartFromPolynomial R) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [projectiveLineChartFromPolynomial]
  · simp [projectiveLineChartFromPolynomial]

end Ladic
