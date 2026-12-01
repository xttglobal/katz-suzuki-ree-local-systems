/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! # The prime-characteristic Artin–Schreier algebra

The monic presentation T^p-T-a gives a finite free algebra of rank p. This is
the affine algebra underlying the additive-character input to the
Fourier–Deligne construction; no Fourier or cohomology assertion is made.
-/

namespace Ladic

open Polynomial

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Nontrivial A]

noncomputable def primeASPolynomial (a : A) : A[X] := X^p - X - C a

theorem primeASPolynomial_monic (a : A) : (primeASPolynomial p a).Monic := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [primeASPolynomial, sub_sub]
  apply monic_X_pow_sub
  simpa only [degree_X_add_C, Nat.cast_one, Nat.one_lt_cast] using hp

theorem primeASPolynomial_natDegree (a : A) : (primeASPolynomial p a).natDegree = p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [primeASPolynomial, natDegree_sub_C,
    natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp), natDegree_X_pow]

omit [Fact p.Prime] [Nontrivial A] in
theorem primeASPolynomial_eval₂ {B : Type*} [CommRing B]
    (f : A →+* B) (a : A) (x : B) :
    (primeASPolynomial p a).eval₂ f x = x^p - x - f a := by
  simp [primeASPolynomial]

abbrev PrimeASAlgebra (a : A) := AdjoinRoot (primeASPolynomial p a)

noncomputable def primeASGenerator (a : A) : PrimeASAlgebra p a :=
  AdjoinRoot.root (primeASPolynomial p a)

instance primeASAlgebra_free (a : A) : Module.Free A (PrimeASAlgebra p a) :=
  (primeASPolynomial_monic p a).free_adjoinRoot

instance primeASAlgebra_finite (a : A) : Module.Finite A (PrimeASAlgebra p a) :=
  (primeASPolynomial_monic p a).finite_adjoinRoot

instance primeASAlgebra_nontrivial (a : A) : Nontrivial (PrimeASAlgebra p a) := by
  refine ⟨⟨AdjoinRoot.mk (primeASPolynomial p a) 1, 0, ?_⟩⟩
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (primeASPolynomial_monic p a) one_ne_zero
    (by rw [natDegree_one, primeASPolynomial_natDegree]; exact (Fact.out : p.Prime).pos)

theorem primeASAlgebra_base_injective (a : A) :
    Function.Injective (algebraMap A (PrimeASAlgebra p a)) :=
  FaithfulSMul.algebraMap_injective A (PrimeASAlgebra p a)

noncomputable def primeASPowerBasis (a : A) : PowerBasis A (PrimeASAlgebra p a) :=
  AdjoinRoot.powerBasis' (primeASPolynomial_monic p a)

theorem primeASAlgebra_finrank (a : A) : Module.finrank A (PrimeASAlgebra p a) = p := by
  rw [(primeASPowerBasis p a).finrank]
  exact primeASPolynomial_natDegree p a

omit [Fact p.Prime] [Nontrivial A] in
theorem primeASGenerator_equation (a : A) :
    primeASGenerator p a ^ p - primeASGenerator p a = algebraMap A (PrimeASAlgebra p a) a := by
  have h := AdjoinRoot.eval₂_root (primeASPolynomial p a)
  rw [primeASPolynomial_eval₂] at h
  exact sub_eq_zero.mp h

variable {B : Type*} [CommRing B] [Algebra A B]

omit [Fact p.Prime] [Nontrivial A] in
noncomputable def primeASLift (a : A) (x : B) (hx : x^p - x = algebraMap A B a) :
    PrimeASAlgebra p a →ₐ[A] B :=
  AdjoinRoot.liftAlgHom (primeASPolynomial p a) (Algebra.ofId A B) x
    (by rw [primeASPolynomial_eval₂]; exact sub_eq_zero.mpr hx)

omit [Fact p.Prime] [Nontrivial A] in
theorem primeASLift_generator (a : A) (x : B) (hx : x^p - x = algebraMap A B a) :
    primeASLift p a x hx (primeASGenerator p a) = x := AdjoinRoot.liftAlgHom_root _ _ _ _

omit [Fact p.Prime] [Nontrivial A] in
theorem primeASAlgebra_hom_ext (a : A) {f g : PrimeASAlgebra p a →ₐ[A] B}
    (h : f (primeASGenerator p a) = g (primeASGenerator p a)) : f = g :=
  AdjoinRoot.algHom_ext h

variable [CharP A p]

instance primeASAlgebra_charP (a : A) : CharP (PrimeASAlgebra p a) p :=
  charP_of_injective_algebraMap (primeASAlgebra_base_injective p a) p

omit [Fact p.Prime] [Nontrivial A] in
theorem primeASPolynomial_derivative (a : A) : (primeASPolynomial p a).derivative = -1 := by
  simp [primeASPolynomial, derivative_pow]

end Ladic
