/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Extension.Presentation.Submersive

@[expose] public section
open Algebra MvPolynomial
universe u v w t
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {ι : Type w} {σ : Type t}

/-- Presentations with identical relations present isomorphic algebras. -/
noncomputable def presentationEquiv (P : Presentation R A ι σ)
    (Q : Presentation R B ι σ) (h : P.relation = Q.relation) : A ≃ₐ[R] B :=
  (P.quotientEquiv.restrictScalars R).symm.trans
    ((Ideal.quotientEquivAlgOfEq R (by
      rw [← P.span_range_relation_eq_ker, ← Q.span_range_relation_eq_ker, h])).trans
      (Q.quotientEquiv.restrictScalars R))

theorem presentationEquiv_aeval (P : Presentation R A ι σ)
    (Q : Presentation R B ι σ) (h : P.relation = Q.relation) (p : MvPolynomial ι R) :
    presentationEquiv P Q h (aeval P.val p) = aeval Q.val p := by
  rw [← P.algebraMap_apply, ← P.quotientEquiv_mk]
  have hp : (P.quotientEquiv.restrictScalars R).symm
      (P.quotientEquiv (Ideal.Quotient.mk P.ker p)) = Ideal.Quotient.mk P.ker p :=
    P.quotientEquiv.symm_apply_apply _
  simp only [presentationEquiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    hp, Ideal.quotientEquivAlgOfEq_mk, Q.quotientEquiv_mk,
    Q.algebraMap_apply]

theorem presentationEquiv_jacobian [Finite σ]
    (P : PreSubmersivePresentation R A ι σ) (Q : PreSubmersivePresentation R B ι σ)
    (h : P.relation = Q.relation) (hm : P.map = Q.map) :
    presentationEquiv P.toPresentation Q.toPresentation h P.jacobian = Q.jacobian := by
  classical
  letI := Fintype.ofFinite σ
  have hmat : P.jacobiMatrix = Q.jacobiMatrix := by
    ext i j
    simp only [PreSubmersivePresentation.jacobiMatrix_apply, h, hm]
  rw [P.jacobian_eq_jacobiMatrix_det, Q.jacobian_eq_jacobiMatrix_det]
  rw [P.algebraMap_apply, Q.algebraMap_apply, presentationEquiv_aeval, hmat]

end Ladic
