/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerAlgebra
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The quadratic Kummer algebra is etale in characteristic three
The unit parameter gives an explicit Bezout certificate for the derivative.
The quotient is equivalent to a standard etale presentation.
-/

namespace Ladic

open Polynomial

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 3]

noncomputable def quadraticKummerEtalePair (a : Aˣ) : StandardEtalePair A where
  f := quadraticKummerPolynomial (a : A)
  monic_f := quadraticKummerPolynomial_monic (a : A)
  g := 1
  cond := ⟨2 * C (↑a⁻¹ : A) * X, - C (↑a⁻¹ : A), 0, by
    rw [quadraticKummerPolynomial_derivative]
    change (2 * X) * (2 * C (↑a⁻¹ : A) * X) +
      (X^2 - C (a : A)) * (- C (↑a⁻¹ : A)) = 1
    have h3 : (3 : A[X]) = 0 := CharP.cast_eq_zero _ 3
    have ha : C (a : A) * C (↑a⁻¹ : A) = (1 : A[X]) := by rw [← map_mul]; simp
    linear_combination C (↑a⁻¹ : A) * X^2 * h3 + ha⟩

noncomputable def quadraticKummerStandardEtaleEquiv (a : Aˣ) : (quadraticKummerEtalePair a).Ring ≃ₐ[A] QuadraticKummerAlgebra (a : A) := by
  let P := quadraticKummerEtalePair a
  have hx : P.HasMap (quadraticKummerGenerator (a : A)) := by
    constructor
    · change (quadraticKummerPolynomial (a : A)).eval₂ (algebraMap A (QuadraticKummerAlgebra (a : A))) (quadraticKummerGenerator (a : A)) = 0
      rw [quadraticKummerPolynomial_eval₂, quadraticKummerGenerator_equation, sub_self]
    · change IsUnit (aeval (quadraticKummerGenerator (a : A)) (1 : A[X]))
      simp
  let f : P.Ring →ₐ[A] QuadraticKummerAlgebra (a : A) := P.lift (quadraticKummerGenerator (a : A)) hx
  let g : QuadraticKummerAlgebra (a : A) →ₐ[A] P.Ring :=
    AdjoinRoot.liftAlgHom (quadraticKummerPolynomial (a : A)) (Algebra.ofId A P.Ring) P.X P.hasMap_X.1
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AdjoinRoot.algHom_ext
    simp [f, g, quadraticKummerGenerator]
  · apply P.hom_ext
    simp [f, g, quadraticKummerGenerator]
    rfl

instance quadraticKummerAlgebra_etale (a : Aˣ) : Algebra.Etale A (QuadraticKummerAlgebra (a : A)) :=
  Algebra.Etale.of_equiv (quadraticKummerStandardEtaleEquiv a)

end Ladic
