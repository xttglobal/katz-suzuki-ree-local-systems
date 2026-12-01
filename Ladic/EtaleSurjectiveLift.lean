/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PresentationEquiv
public import Ladic.JacobianLocalization

@[expose] public section
open Algebra MvPolynomial TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S B : Type u) [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra S B]

/-- Lift an étale algebra across any surjective base map by lifting equations
and inverting their Jacobian. This is the lifting input to Bhatt–Scholze 2.2.12. -/
theorem etale_exists_lift_of_surjective
    (hs : Function.Surjective (algebraMap R S)) [Algebra.Etale S B] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A),
      Algebra.Etale R A ∧ Nonempty (S ⊗[R] A ≃ₐ[S] B) := by
  classical
  haveI : IsStandardSmoothOfRelativeDimension 0 S B :=
    Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  obtain ⟨ι, σ, hσ, hι, P, hdim⟩ :=
    IsStandardSmoothOfRelativeDimension.out (n := 0) (R := S) (S := B)
  haveI := hσ
  haveI := hι
  choose v hv using fun i => MvPolynomial.map_surjective (σ := ι) _ hs (P.relation i)
  let A₀ := MvPolynomial ι R ⧸ Ideal.span (Set.range v)
  let Q : PreSubmersivePresentation R A₀ ι σ :=
    PreSubmersivePresentation.naive (v := v) P.map P.map_inj
  have hrel : (Q.baseChange S).relation = P.relation := funext hv
  let e : S ⊗[R] A₀ ≃ₐ[S] B :=
    presentationEquiv (Q.baseChange S).toPresentation P.toPresentation hrel
  have he : e ((1 : S) ⊗ₜ[R] Q.jacobian) = P.jacobian := by
    rw [← Q.baseChange_jacobian S]
    exact presentationEquiv_jacobian (Q.baseChange S) P.toPreSubmersivePresentation hrel rfl
  have hu : IsUnit ((1 : S) ⊗ₜ[R] Q.jacobian) := by
    have h := P.jacobian_isUnit.map e.symm.toRingHom
    change IsUnit (e.symm P.jacobian) at h
    rw [← he, AlgEquiv.symm_apply_apply] at h
    exact h
  let A := Localization.Away Q.jacobian
  have hQdim : Q.dimension = 0 := hdim
  refine ⟨A, inferInstance, inferInstance, etale_jacobianLocalization Q hQdim, ?_⟩
  let e₁ : S ⊗[R] A ≃ₐ[S] Localization.Away ((1 : S) ⊗ₜ[R] Q.jacobian) :=
    IsLocalization.Away.tensorProductEquivTMulRight R S Q.jacobian A
  let e₂ : S ⊗[R] A₀ ≃ₐ[S ⊗[R] A₀]
      Localization.Away ((1 : S) ⊗ₜ[R] Q.jacobian) :=
    IsLocalization.atUnits _ _ (Submonoid.powers_le.mpr hu)
  exact ⟨e₁.trans ((e₂.restrictScalars S).symm.trans e)⟩

end Ladic
