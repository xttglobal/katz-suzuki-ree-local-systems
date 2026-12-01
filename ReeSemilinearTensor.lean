/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.TensorProduct.Maps

/-! Base-changing the two factors along compatible semilinear ring maps. -/

noncomputable section
namespace Ree.LaurentTower
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {R S A B C D : Type*}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra R A] [Algebra R B] [Algebra S C] [Algebra S D]

def reeSemilinearTensorHom (r : R →+* S) (a : A →+* C) (b : B →+* D)
    (ha : ∀ z : R, a (algebraMap R A z) = algebraMap S C (r z))
    (hb : ∀ z : R, b (algebraMap R B z) = algebraMap S D (r z)) :
    (A ⊗[R] B) →+* (C ⊗[S] D) := by
  let T := C ⊗[S] D
  letI : Algebra R T := ((algebraMap S T).comp r).toAlgebra
  let i : C →ₐ[S] T := Algebra.TensorProduct.includeLeft
  let j : D →ₐ[S] T := Algebra.TensorProduct.includeRight
  let f : A →ₐ[R] T := ⟨i.toRingHom.comp a, fun x => by
    change i (a (algebraMap R A x)) = algebraMap S T (r x)
    rw [ha, i.commutes]⟩
  let g : B →ₐ[R] T := ⟨j.toRingHom.comp b, fun x => by
    change j (b (algebraMap R B x)) = algebraMap S T (r x)
    rw [hb, j.commutes]⟩
  exact (Algebra.TensorProduct.productMap f g).toRingHom

theorem reeSemilinearTensorHom_tmul (r : R →+* S) (a : A →+* C) (b : B →+* D)
    (ha : ∀ z : R, a (algebraMap R A z) = algebraMap S C (r z))
    (hb : ∀ z : R, b (algebraMap R B z) = algebraMap S D (r z))
    (x : A) (y : B) :
    reeSemilinearTensorHom r a b ha hb (x ⊗ₜ[R] y) = a x ⊗ₜ[S] b y := by
  change (a x ⊗ₜ[S] (1 : D)) * ((1 : C) ⊗ₜ[S] b y) = _
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

def reeSemilinearTensorEquiv (r : R ≃+* S) (a : A ≃+* C) (b : B ≃+* D)
    (ha : ∀ z : R, a (algebraMap R A z) = algebraMap S C (r z))
    (hb : ∀ z : R, b (algebraMap R B z) = algebraMap S D (r z)) :
    (A ⊗[R] B) ≃+* (C ⊗[S] D) := by
  have ha' (z : S) : a.symm (algebraMap S C z) = algebraMap R A (r.symm z) := by
    apply a.injective
    rw [a.apply_symm_apply, ha, r.apply_symm_apply]
  have hb' (z : S) : b.symm (algebraMap S D z) = algebraMap R B (r.symm z) := by
    apply b.injective
    rw [b.apply_symm_apply, hb, r.apply_symm_apply]
  let f := reeSemilinearTensorHom r.toRingHom a.toRingHom b.toRingHom ha hb
  let g := reeSemilinearTensorHom r.symm.toRingHom a.symm.toRingHom b.symm.toRingHom ha' hb'
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply RingHom.ext
    intro x
    change f (g x) = x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      simp only [f, g, reeSemilinearTensorHom_tmul, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  · apply RingHom.ext
    intro x
    change g (f x) = x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      simp only [f, g, reeSemilinearTensorHom_tmul, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.symm_apply_apply]
    | add x y hx hy => simp only [map_add, hx, hy]

theorem reeSemilinearTensorEquiv_tmul (r : R ≃+* S) (a : A ≃+* C) (b : B ≃+* D)
    (ha : ∀ z : R, a (algebraMap R A z) = algebraMap S C (r z))
    (hb : ∀ z : R, b (algebraMap R B z) = algebraMap S D (r z))
    (x : A) (y : B) :
    reeSemilinearTensorEquiv r a b ha hb (x ⊗ₜ[R] y) = a x ⊗ₜ[S] b y :=
  reeSemilinearTensorHom_tmul r.toRingHom a.toRingHom b.toRingHom ha hb x y

/-- Evaluate an intertwining square on a pure tensor without unfolding
the two scalar extension maps. -/
theorem reeSemilinearTensor_square_tmul
    {Q : Type*} [CommRing Q]
    (r : R ≃+* S) (a : A ≃+* C) (b : B ≃+* D)
    (ha : ∀ z : R, a (algebraMap R A z) = algebraMap S C (r z))
    (hb : ∀ z : R, b (algebraMap R B z) = algebraMap S D (r z))
    (e : (A ⊗[R] B) →+* Q) (e' : (C ⊗[S] D) →+* Q) (f : Q →+* Q)
    (h : f.comp e = e'.comp (reeSemilinearTensorEquiv r a b ha hb).toRingHom)
    (x : A) (y : B) :
    f (e (x ⊗ₜ[R] y)) = e' (a x ⊗ₜ[S] b y) :=
  (RingHom.congr_fun h (x ⊗ₜ[R] y)).trans
    (congrArg e' (reeSemilinearTensorEquiv_tmul r a b ha hb x y))

end Ree.LaurentTower
