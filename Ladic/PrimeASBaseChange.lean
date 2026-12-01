/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASAlgebra
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

/-! # Base change of the Artin–Schreier algebra

The universal presentation commutes with arbitrary extension of base rings.
The comparison uses the tensor product and sends the universal root to the
universal root. This algebraic assertion needs no characteristic
assumption; the finite étale interpretation uses characteristic p.
-/

namespace Ladic

open scoped TensorProduct

variable (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

noncomputable def primeASBaseChangeHom (a : A) :
    PrimeASAlgebra p a →ₐ[A] PrimeASAlgebra p (algebraMap A B a) :=
  primeASLift p a (primeASGenerator p (algebraMap A B a)) (by
    rw [primeASGenerator_equation, ← IsScalarTower.algebraMap_apply])

theorem primeASBaseChangeHom_generator (a : A) :
    primeASBaseChangeHom p (B := B) a (primeASGenerator p a) =
      primeASGenerator p (algebraMap A B a) := primeASLift_generator p a _ _

noncomputable def primeASTensorForward (a : A) :
    B ⊗[A] PrimeASAlgebra p a →ₐ[B] PrimeASAlgebra p (algebraMap A B a) :=
  AlgHom.liftEquiv A B _ _ (primeASBaseChangeHom p a)

theorem primeASTensorForward_includeRight (a : A) :
    ((primeASTensorForward p (B := B) a).restrictScalars A).comp
      Algebra.TensorProduct.includeRight = primeASBaseChangeHom p a :=
  (AlgHom.liftEquiv A B _ _).left_inv _

noncomputable def primeASTensorBackward (a : A) :
    PrimeASAlgebra p (algebraMap A B a) →ₐ[B] B ⊗[A] PrimeASAlgebra p a :=
  primeASLift p (algebraMap A B a)
    ((Algebra.TensorProduct.includeRight : PrimeASAlgebra p a →ₐ[A] B ⊗[A] PrimeASAlgebra p a)
      (primeASGenerator p a)) (by
    rw [← map_pow, ← map_sub, primeASGenerator_equation, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply])

theorem primeASTensorBackward_generator (a : A) :
    primeASTensorBackward p (B := B) a (primeASGenerator p (algebraMap A B a)) =
      (Algebra.TensorProduct.includeRight : PrimeASAlgebra p a →ₐ[A] B ⊗[A] PrimeASAlgebra p a)
        (primeASGenerator p a) := primeASLift_generator p _ _ _

theorem primeASTensorForward_generator (a : A) :
    primeASTensorForward p (B := B) a
      ((Algebra.TensorProduct.includeRight : PrimeASAlgebra p a →ₐ[A] B ⊗[A] PrimeASAlgebra p a)
        (primeASGenerator p a)) = primeASGenerator p (algebraMap A B a) := by
  have h := congrArg (fun f : PrimeASAlgebra p a →ₐ[A] PrimeASAlgebra p (algebraMap A B a) =>
    f (primeASGenerator p a)) (primeASTensorForward_includeRight p (B := B) a)
  exact h.trans (primeASBaseChangeHom_generator p a)

noncomputable def primeASBaseChangeEquiv (a : A) :
    B ⊗[A] PrimeASAlgebra p a ≃ₐ[B] PrimeASAlgebra p (algebraMap A B a) := by
  refine AlgEquiv.ofAlgHom (primeASTensorForward p a) (primeASTensorBackward p a) ?_ ?_
  · apply primeASAlgebra_hom_ext
    change primeASTensorForward p a (primeASTensorBackward p a (primeASGenerator p _)) = _
    rw [primeASTensorBackward_generator, primeASTensorForward_generator]
    rfl
  · apply Algebra.TensorProduct.ext_ring
    apply primeASAlgebra_hom_ext
    change primeASTensorBackward p a (primeASTensorForward p a
      ((Algebra.TensorProduct.includeRight : PrimeASAlgebra p a →ₐ[A] B ⊗[A] PrimeASAlgebra p a)
        (primeASGenerator p a))) = _
    rw [primeASTensorForward_generator, primeASTensorBackward_generator]
    rfl

end Ladic
