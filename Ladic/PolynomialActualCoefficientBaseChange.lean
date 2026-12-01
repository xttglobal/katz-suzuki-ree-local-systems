/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.TensorProduct.Basic

/-! The original polynomial algebra after arbitrary coefficient extension,
with explicit formulas on every original polynomial and on its variable. -/
noncomputable section
namespace Ladic
open Polynomial
open scoped TensorProduct
variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

def polynomialActualTensorForward : B ⊗[R] R[X] →ₐ[B] B[X] :=
  AlgHom.liftEquiv R B _ _ (Polynomial.mapAlgHom (Algebra.ofId R B))

theorem polynomialActualTensorForward_one_tmul (p : R[X]) :
    polynomialActualTensorForward R B (1 ⊗ₜ[R] p) = p.map (algebraMap R B) := by
  rw [polynomialActualTensorForward, AlgHom.liftEquiv_tmul, one_smul]
  rfl

def polynomialActualTensorBackward : B[X] →ₐ[B] B ⊗[R] R[X] :=
  Polynomial.aeval (1 ⊗ₜ[R] (X : R[X]))

theorem polynomialActualTensorBackward_X :
    polynomialActualTensorBackward R B X = 1 ⊗ₜ[R] (X : R[X]) :=
  Polynomial.aeval_X _

def polynomialActualCoefficientBaseChangeEquiv : B ⊗[R] R[X] ≃ₐ[B] B[X] := by
  refine AlgEquiv.ofAlgHom (polynomialActualTensorForward R B)
    (polynomialActualTensorBackward R B) ?_ ?_
  · apply Polynomial.algHom_ext
    change polynomialActualTensorForward R B (polynomialActualTensorBackward R B X) = X
    rw [polynomialActualTensorBackward_X, polynomialActualTensorForward_one_tmul,
      Polynomial.map_X]
  · apply Algebra.TensorProduct.ext_ring
    apply Polynomial.algHom_ext
    change polynomialActualTensorBackward R B
      (polynomialActualTensorForward R B (1 ⊗ₜ[R] (X : R[X]))) = 1 ⊗ₜ[R] (X : R[X])
    rw [polynomialActualTensorForward_one_tmul, Polynomial.map_X,
      polynomialActualTensorBackward_X]

theorem polynomialActualCoefficientBaseChangeEquiv_one_tmul (p : R[X]) :
    polynomialActualCoefficientBaseChangeEquiv R B (1 ⊗ₜ[R] p) =
      p.map (algebraMap R B) := polynomialActualTensorForward_one_tmul R B p

end Ladic
