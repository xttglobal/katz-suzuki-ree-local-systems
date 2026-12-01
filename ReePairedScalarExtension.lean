/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSemilinearTensor
import Mathlib.RingTheory.TensorProduct.Pi

/-! Scalar extension and a simultaneous action on the two factors of a
product, with an optional interchange. -/

noncomputable section
namespace Ree.LaurentTower
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {R T A B : Type}
  [CommRing R] [CommRing T] [CommRing A] [CommRing B]
  [Algebra R T] [Algebra R A] [Algebra T B]

def reePairedScalarExtension (e : T ⊗[R] A ≃ₐ[T] B) :
    T ⊗[R] (A × A) ≃ₐ[T] B × B :=
  (Algebra.TensorProduct.prodRight R T T A A).trans (e.prodCongr e)

theorem reePairedScalarExtension_tmul (e : T ⊗[R] A ≃ₐ[T] B) (x : T) (y z : A) :
    reePairedScalarExtension e (x ⊗ₜ[R] (y, z)) = (e (x ⊗ₜ[R] y), e (x ⊗ₜ[R] z)) := by
  simp only [reePairedScalarExtension, AlgEquiv.trans_apply, Algebra.TensorProduct.prodRight_tmul,
    AlgEquiv.prodCongr_apply, Equiv.prodCongr_apply, Prod.map]
  rfl

/-- Apply the same operator to both factors and, if specified, exchange
them. -/
def reePairedAction {C : Type} [CommRing C] (f : C ≃+* C) (swap : Bool) : (C × C) ≃+* (C × C) :=
  (f.prodCongr f).trans (if swap then RingEquiv.prodComm else RingEquiv.refl _)

theorem reePairedAction_base (r : R ≃+* R) (a : A ≃+* A) (swap : Bool)
    (h : ∀ z : R, a (algebraMap R A z) = algebraMap R A (r z)) (z : R) :
    reePairedAction a swap (algebraMap R (A × A) z) = algebraMap R (A × A) (r z) := by
  cases swap <;> exact Prod.ext (h z) (h z)

/-- Scalar extension preserves both the simultaneous operator and the
exchanging of the two sheets. -/
theorem reePairedScalarExtension_natural
    (r : R ≃+* R) (t : T ≃+* T) (a : A ≃+* A) (f : B ≃+* B) (swap : Bool)
    (ht : ∀ z : R, t (algebraMap R T z) = algebraMap R T (r z))
    (ha : ∀ z : R, a (algebraMap R A z) = algebraMap R A (r z))
    (e : T ⊗[R] A ≃ₐ[T] B)
    (h : ∀ (x : T) (y : A), f (e (x ⊗ₜ[R] y)) = e (t x ⊗ₜ[R] a y)) :
    (reePairedAction f swap).toRingHom.comp (reePairedScalarExtension e).toRingHom =
      (reePairedScalarExtension e).toRingHom.comp
        (reeSemilinearTensorEquiv r t (reePairedAction a swap) ht
          (reePairedAction_base r a swap ha)).toRingHom := by
  let U := reeSemilinearTensorEquiv r t (reePairedAction a swap) ht (reePairedAction_base r a swap ha)
  have ut (x : T) (p : A × A) : U (x ⊗ₜ[R] p) = t x ⊗ₜ[R] reePairedAction a swap p :=
    reeSemilinearTensorEquiv_tmul r t _ ht (reePairedAction_base r a swap ha) x p
  apply RingHom.ext
  intro q
  induction q using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x p =>
    obtain ⟨y,z⟩ := p
    change reePairedAction f swap (reePairedScalarExtension e (x ⊗ₜ[R] (y,z))) =
      reePairedScalarExtension e (U (x ⊗ₜ[R] (y,z)))
    rw [ut, reePairedScalarExtension_tmul]
    cases swap
    · change (f (e (x ⊗ₜ[R] y)), f (e (x ⊗ₜ[R] z))) =
        reePairedScalarExtension e (t x ⊗ₜ[R] (a y,a z))
      rw [reePairedScalarExtension_tmul]
      exact Prod.ext (h x y) (h x z)
    · change (f (e (x ⊗ₜ[R] z)), f (e (x ⊗ₜ[R] y))) =
        reePairedScalarExtension e (t x ⊗ₜ[R] (a z,a y))
      rw [reePairedScalarExtension_tmul]
      exact Prod.ext (h x z) (h x y)

/-- Scalar extension preserves a commuting semilinear square on the two
factors jointly. -/
theorem reePairedScalarExtension_natural_of_square
    (r : R ≃+* R) (t : T ≃+* T) (a : A ≃+* A) (f : B ≃+* B) (swap : Bool)
    (ht : ∀ z : R, t (algebraMap R T z) = algebraMap R T (r z))
    (ha : ∀ z : R, a (algebraMap R A z) = algebraMap R A (r z))
    (e : T ⊗[R] A ≃ₐ[T] B)
    (h : f.toRingHom.comp e.toRingHom =
      e.toRingHom.comp (reeSemilinearTensorEquiv r t a ht ha).toRingHom) :
    (reePairedAction f swap).toRingHom.comp (reePairedScalarExtension e).toRingHom =
      (reePairedScalarExtension e).toRingHom.comp
        (reeSemilinearTensorEquiv r t (reePairedAction a swap) ht
          (reePairedAction_base r a swap ha)).toRingHom :=
  reePairedScalarExtension_natural r t a f swap ht ha e
    (reeSemilinearTensor_square_tmul r t a ht ha e.toRingHom e.toRingHom f.toRingHom h)

end Ree.LaurentTower
