/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerAlgebra
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

/-! # Arbitrary tensor base change for the quadratic Kummer algebra
The tensor comparison carries the universal root to the universal root.
-/

namespace Ladic

open scoped TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

noncomputable def quadraticKummerBaseChangeHom (a : A) :
    QuadraticKummerAlgebra a →ₐ[A] QuadraticKummerAlgebra (algebraMap A B a) :=
  quadraticKummerLift a (quadraticKummerGenerator (algebraMap A B a)) (by
    rw [quadraticKummerGenerator_equation, ← IsScalarTower.algebraMap_apply])

theorem quadraticKummerBaseChangeHom_generator (a : A) :
    quadraticKummerBaseChangeHom (B := B) a (quadraticKummerGenerator a) =
      quadraticKummerGenerator (algebraMap A B a) := quadraticKummerLift_generator a _ _

noncomputable def quadraticKummerTensorForward (a : A) :
    B ⊗[A] QuadraticKummerAlgebra a →ₐ[B] QuadraticKummerAlgebra (algebraMap A B a) :=
  AlgHom.liftEquiv A B _ _ (quadraticKummerBaseChangeHom a)

theorem quadraticKummerTensorForward_includeRight (a : A) :
    ((quadraticKummerTensorForward (B := B) a).restrictScalars A).comp
      Algebra.TensorProduct.includeRight = quadraticKummerBaseChangeHom a :=
  (AlgHom.liftEquiv A B _ _).left_inv _

noncomputable def quadraticKummerTensorBackward (a : A) :
    QuadraticKummerAlgebra (algebraMap A B a) →ₐ[B] B ⊗[A] QuadraticKummerAlgebra a :=
  quadraticKummerLift (algebraMap A B a)
    ((Algebra.TensorProduct.includeRight : QuadraticKummerAlgebra a →ₐ[A] B ⊗[A] QuadraticKummerAlgebra a)
      (quadraticKummerGenerator a)) (by
    rw [← map_pow, quadraticKummerGenerator_equation, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply])

theorem quadraticKummerTensorBackward_generator (a : A) :
    quadraticKummerTensorBackward (B := B) a (quadraticKummerGenerator (algebraMap A B a)) =
      (Algebra.TensorProduct.includeRight : QuadraticKummerAlgebra a →ₐ[A] B ⊗[A] QuadraticKummerAlgebra a)
        (quadraticKummerGenerator a) := quadraticKummerLift_generator _ _ _

theorem quadraticKummerTensorForward_generator (a : A) :
    quadraticKummerTensorForward (B := B) a
      ((Algebra.TensorProduct.includeRight : QuadraticKummerAlgebra a →ₐ[A] B ⊗[A] QuadraticKummerAlgebra a)
        (quadraticKummerGenerator a)) = quadraticKummerGenerator (algebraMap A B a) := by
  have h := congrArg (fun f : QuadraticKummerAlgebra a →ₐ[A] QuadraticKummerAlgebra (algebraMap A B a) =>
    f (quadraticKummerGenerator a)) (quadraticKummerTensorForward_includeRight (B := B) a)
  exact h.trans (quadraticKummerBaseChangeHom_generator a)

noncomputable def quadraticKummerBaseChangeEquiv (a : A) :
    B ⊗[A] QuadraticKummerAlgebra a ≃ₐ[B] QuadraticKummerAlgebra (algebraMap A B a) := by
  refine AlgEquiv.ofAlgHom (quadraticKummerTensorForward a) (quadraticKummerTensorBackward a) ?_ ?_
  · apply quadraticKummerAlgebra_hom_ext
    change quadraticKummerTensorForward a (quadraticKummerTensorBackward a (quadraticKummerGenerator _)) = _
    rw [quadraticKummerTensorBackward_generator, quadraticKummerTensorForward_generator]
    rfl
  · apply Algebra.TensorProduct.ext_ring
    apply quadraticKummerAlgebra_hom_ext
    change quadraticKummerTensorBackward a (quadraticKummerTensorForward a
      ((Algebra.TensorProduct.includeRight : QuadraticKummerAlgebra a →ₐ[A] B ⊗[A] QuadraticKummerAlgebra a)
        (quadraticKummerGenerator a))) = _
    rw [quadraticKummerTensorForward_generator, quadraticKummerTensorBackward_generator]
    rfl

end Ladic
