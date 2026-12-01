/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittCoordinates
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Free

/-! The quadratic Artin–Schreier algebra over a nontrivial base ring.
Its monic presentation gives a free rank-two module and its usual
universal mapping property.
-/

namespace Suzuki

open Polynomial

variable {A : Type*} [CommRing A] [Nontrivial A]

noncomputable def asPolynomial (a : A) : A[X] := X ^ 2 + X - C a

theorem asPolynomial_monic (a : A) : (asPolynomial a).Monic := by
  rw [asPolynomial, add_sub_assoc]
  apply monic_X_pow_add
  norm_num [degree_X_sub_C]

theorem asPolynomial_natDegree (a : A) : (asPolynomial a).natDegree = 2 := by
  rw [asPolynomial, natDegree_sub_C, natDegree_add_eq_left_of_natDegree_lt (by norm_num), natDegree_X_pow]

omit [Nontrivial A] in
theorem asPolynomial_eval₂ {B : Type*} [CommRing B] (f : A →+* B) (a : A) (x : B) :
    (asPolynomial a).eval₂ f x = x ^ 2 + x - f a := by
  simp [asPolynomial]

abbrev ASAlgebra (a : A) := AdjoinRoot (asPolynomial a)

noncomputable def asGenerator (a : A) : ASAlgebra a := AdjoinRoot.root (asPolynomial a)

instance asAlgebra_free (a : A) : Module.Free A (ASAlgebra a) :=
  (asPolynomial_monic a).free_adjoinRoot

instance asAlgebra_finite (a : A) : Module.Finite A (ASAlgebra a) :=
  (asPolynomial_monic a).finite_adjoinRoot

instance asAlgebra_nontrivial (a : A) : Nontrivial (ASAlgebra a) := by
  refine ⟨⟨AdjoinRoot.mk (asPolynomial a) 1, 0, ?_⟩⟩
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (asPolynomial_monic a) one_ne_zero
    (by rw [natDegree_one, asPolynomial_natDegree]; decide)

theorem asAlgebra_base_injective (a : A) : Function.Injective (algebraMap A (ASAlgebra a)) :=
  FaithfulSMul.algebraMap_injective A (ASAlgebra a)

noncomputable def asPowerBasis (a : A) : PowerBasis A (ASAlgebra a) :=
  AdjoinRoot.powerBasis' (asPolynomial_monic a)

theorem asPowerBasis_dim (a : A) : (asPowerBasis a).dim = 2 := asPolynomial_natDegree a

theorem asAlgebra_finrank (a : A) : Module.finrank A (ASAlgebra a) = 2 := by
  rw [(asPowerBasis a).finrank, asPowerBasis_dim]

omit [Nontrivial A] in
theorem asGenerator_equation (a : A) :
    asGenerator a ^ 2 + asGenerator a = algebraMap A (ASAlgebra a) a := by
  have hh := AdjoinRoot.eval₂_root (asPolynomial a)
  rw [asPolynomial_eval₂] at hh
  exact sub_eq_zero.mp hh

variable {B : Type*} [CommRing B] [Algebra A B]

noncomputable def asLift (a : A) (x : B) (hx : x ^ 2 + x = algebraMap A B a) : ASAlgebra a →ₐ[A] B :=
  AdjoinRoot.liftAlgHom (asPolynomial a) (Algebra.ofId A B) x
    (by rw [asPolynomial_eval₂]; exact sub_eq_zero.mpr hx)

omit [Nontrivial A] in
theorem asLift_generator (a : A) (x : B) (hx : x ^ 2 + x = algebraMap A B a) :
    asLift a x hx (asGenerator a) = x := AdjoinRoot.liftAlgHom_root _ _ _ _

omit [Nontrivial A] in
theorem asAlgebra_hom_ext (a : A) {f g : ASAlgebra a →ₐ[A] B}
    (h : f (asGenerator a) = g (asGenerator a)) : f = g := AdjoinRoot.algHom_ext h

variable [CharP A 2]

instance asAlgebra_charP (a : A) : CharP (ASAlgebra a) 2 := charP_of_injective_algebraMap (asAlgebra_base_injective a) 2

omit [Nontrivial A] in
theorem asPolynomial_derivative (a : A) : (asPolynomial a).derivative = 1 := by
  simp [asPolynomial, derivative_pow, CharTwo.two_eq_zero]

end Suzuki
