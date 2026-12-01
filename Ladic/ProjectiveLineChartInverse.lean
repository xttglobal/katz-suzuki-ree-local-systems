/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineChart

@[expose] public section

/-! Homogeneous fractions identify the affine projective-line chart with R[X]. -/
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem localization_mk_power (x a : R) (n : ℕ) :
    (Localization.mk a ⟨x ^ n, n, rfl⟩ : Localization.Away x) =
      algebraMap R (Localization.Away x) a *
        IsLocalization.Away.invSelf x ^ n := by
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  simpa [IsLocalization.Away.invSelf] using
    IsLocalization.mk'_pow (S := Localization.Away x) 1 (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x) n

abbrev ProjectiveLineChartLocalization := Localization.Away (MvPolynomial.X false : MvPolynomial Bool R)

@[simp] theorem projectiveLineChartConstant_val (r : R) :
    (projectiveLineChartConstant R r).val =
      algebraMap (MvPolynomial Bool R) (ProjectiveLineChartLocalization R) (MvPolynomial.C r) := by
  change (Localization.mk (MvPolynomial.C r) 1 : ProjectiveLineChartLocalization R) = _
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_one _ _

theorem projectiveLineChartCoordinate_val :
    (projectiveLineChartCoordinate R).val =
      algebraMap (MvPolynomial Bool R) (ProjectiveLineChartLocalization R) (MvPolynomial.X true) *
        IsLocalization.Away.invSelf (S := ProjectiveLineChartLocalization R) (MvPolynomial.X false : MvPolynomial Bool R) := by
  change (Localization.mk (MvPolynomial.X true) ⟨MvPolynomial.X false ^ 1, 1, rfl⟩ :
    ProjectiveLineChartLocalization R) = _
  rw [localization_mk_power]
  simp

theorem projectiveLineChartFromPolynomial_dehomogenize (p : MvPolynomial Bool R) :
    (projectiveLineChartFromPolynomial R (projectiveLineDehomogenize R p)).val =
      MvPolynomial.eval₂
        ((algebraMap (MvPolynomial Bool R) (ProjectiveLineChartLocalization R)).comp MvPolynomial.C)
        (fun b => IsLocalization.Away.invSelf (S := ProjectiveLineChartLocalization R) (MvPolynomial.X false : MvPolynomial Bool R) *
          algebraMap (MvPolynomial Bool R) (ProjectiveLineChartLocalization R) (MvPolynomial.X b)) p := by
  let v := algebraMap (ProjectiveLineChartRing R) (ProjectiveLineChartLocalization R)
  have h : (v.comp (projectiveLineChartFromPolynomial R)).comp (projectiveLineDehomogenize R) =
      MvPolynomial.eval₂Hom
        ((algebraMap (MvPolynomial Bool R) (ProjectiveLineChartLocalization R)).comp MvPolynomial.C)
        (fun b => IsLocalization.Away.invSelf (S := ProjectiveLineChartLocalization R) (MvPolynomial.X false : MvPolynomial Bool R) *
          algebraMap (MvPolynomial Bool R) (ProjectiveLineChartLocalization R) (MvPolynomial.X b)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [v, projectiveLineDehomogenize, projectiveLineChartFromPolynomial]
    · intro b
      cases b <;> simp [v, projectiveLineDehomogenize, projectiveLineChartFromPolynomial,
        projectiveLineChartCoordinate_val, mul_comm]
      rw [mul_comm]
      exact (IsLocalization.Away.mul_invSelf _).symm
  exact DFunLike.congr_fun h p

theorem projectiveLineChartFromPolynomial_to (z : ProjectiveLineChartRing R) :
    projectiveLineChartFromPolynomial R (projectiveLineChartToPolynomial R z) = z := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (projectiveLineGrading R)
    (MvPolynomial.isHomogeneous_X R false) z
  apply val_injective
  rw [projectiveLineChartToPolynomial_mk, projectiveLineChartFromPolynomial_dehomogenize,
    homogeneous_eval₂_rescale _ _ _ (show p.IsHomogeneous n by simpa using hp),
    Away.val_mk, localization_mk_power]
  have h : MvPolynomial.eval₂Hom
      ((algebraMap (MvPolynomial Bool R) (ProjectiveLineChartLocalization R)).comp MvPolynomial.C)
      (fun b => algebraMap (MvPolynomial Bool R) (ProjectiveLineChartLocalization R) (MvPolynomial.X b)) =
        algebraMap (MvPolynomial Bool R) (ProjectiveLineChartLocalization R) := by
    ext <;> simp
  rw [show MvPolynomial.eval₂ _ _ p =
      algebraMap (MvPolynomial Bool R) (ProjectiveLineChartLocalization R) p from DFunLike.congr_fun h p]
  exact mul_comm _ _

noncomputable def projectiveLineChartEquiv : Polynomial R ≃+* ProjectiveLineChartRing R :=
  RingEquiv.ofRingHom (projectiveLineChartFromPolynomial R) (projectiveLineChartToPolynomial R)
    (RingHom.ext (projectiveLineChartFromPolynomial_to R))
    (projectiveLineChartToPolynomial_comp_from R)

end Ladic
