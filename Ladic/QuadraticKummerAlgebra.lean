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
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The quadratic Kummer algebra
The monic algebra A[z]/(z^2-a) is finite free of rank two. When a is a
unit, its universal root is a unit. Etaleness is proved separately.
-/
namespace Ladic
open Polynomial
variable {A : Type*} [CommRing A] [Nontrivial A]

noncomputable def quadraticKummerPolynomial (a : A) : A[X] := X^2 - C a

omit [Nontrivial A] in
theorem quadraticKummerPolynomial_monic (a : A) : (quadraticKummerPolynomial a).Monic := by
  exact monic_X_pow_sub_C a (by decide)

theorem quadraticKummerPolynomial_natDegree (a : A) : (quadraticKummerPolynomial a).natDegree = 2 := by
  simp [quadraticKummerPolynomial]

omit [Nontrivial A] in
theorem quadraticKummerPolynomial_eval₂ {B : Type*} [CommRing B]
    (f : A →+* B) (a : A) (x : B) :
    (quadraticKummerPolynomial a).eval₂ f x = x^2 - f a := by simp [quadraticKummerPolynomial]

abbrev QuadraticKummerAlgebra (a : A) := AdjoinRoot (quadraticKummerPolynomial a)
noncomputable def quadraticKummerGenerator (a : A) : QuadraticKummerAlgebra a :=
  AdjoinRoot.root (quadraticKummerPolynomial a)

instance quadraticKummerAlgebra_free (a : A) : Module.Free A (QuadraticKummerAlgebra a) :=
  (quadraticKummerPolynomial_monic a).free_adjoinRoot
instance quadraticKummerAlgebra_finite (a : A) : Module.Finite A (QuadraticKummerAlgebra a) :=
  (quadraticKummerPolynomial_monic a).finite_adjoinRoot
instance quadraticKummerAlgebra_nontrivial (a : A) : Nontrivial (QuadraticKummerAlgebra a) := by
  refine ⟨⟨AdjoinRoot.mk (quadraticKummerPolynomial a) 1, 0, ?_⟩⟩
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (quadraticKummerPolynomial_monic a) one_ne_zero
    (by rw [natDegree_one, quadraticKummerPolynomial_natDegree]; decide)

theorem quadraticKummerAlgebra_base_injective (a : A) :
    Function.Injective (algebraMap A (QuadraticKummerAlgebra a)) :=
  FaithfulSMul.algebraMap_injective A (QuadraticKummerAlgebra a)
noncomputable def quadraticKummerPowerBasis (a : A) : PowerBasis A (QuadraticKummerAlgebra a) :=
  AdjoinRoot.powerBasis' (quadraticKummerPolynomial_monic a)
theorem quadraticKummerAlgebra_finrank (a : A) : Module.finrank A (QuadraticKummerAlgebra a) = 2 := by
  rw [(quadraticKummerPowerBasis a).finrank]
  exact quadraticKummerPolynomial_natDegree a

omit [Nontrivial A] in
theorem quadraticKummerGenerator_equation (a : A) :
    quadraticKummerGenerator a ^ 2 = algebraMap A (QuadraticKummerAlgebra a) a := by
  have h := AdjoinRoot.eval₂_root (quadraticKummerPolynomial a)
  rw [quadraticKummerPolynomial_eval₂] at h
  exact sub_eq_zero.mp h

noncomputable def quadraticKummerRootUnit (a : Aˣ) : (QuadraticKummerAlgebra (a : A))ˣ where
  val := quadraticKummerGenerator (a : A)
  inv := quadraticKummerGenerator (a : A) * algebraMap A _ (↑a⁻¹ : A)
  val_inv := by rw [← mul_assoc, ← pow_two, quadraticKummerGenerator_equation, ← map_mul]; simp
  inv_val := by rw [mul_right_comm, ← pow_two, quadraticKummerGenerator_equation, ← map_mul]; simp

variable {B : Type*} [CommRing B] [Algebra A B]
omit [Nontrivial A] in
noncomputable def quadraticKummerLift (a : A) (x : B) (hx : x^2 = algebraMap A B a) :
    QuadraticKummerAlgebra a →ₐ[A] B :=
  AdjoinRoot.liftAlgHom (quadraticKummerPolynomial a) (Algebra.ofId A B) x
    (by rw [quadraticKummerPolynomial_eval₂]; exact sub_eq_zero.mpr hx)
omit [Nontrivial A] in
theorem quadraticKummerLift_generator (a : A) (x : B) (hx : x^2 = algebraMap A B a) :
    quadraticKummerLift a x hx (quadraticKummerGenerator a) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
omit [Nontrivial A] in
theorem quadraticKummerAlgebra_hom_ext (a : A) {f g : QuadraticKummerAlgebra a →ₐ[A] B}
    (h : f (quadraticKummerGenerator a) = g (quadraticKummerGenerator a)) : f = g :=
  AdjoinRoot.algHom_ext h

instance quadraticKummerAlgebra_charP (a : A) (p : ℕ) [CharP A p] : CharP (QuadraticKummerAlgebra a) p :=
  charP_of_injective_algebraMap (quadraticKummerAlgebra_base_injective a) p

omit [Nontrivial A] in
theorem quadraticKummerPolynomial_derivative (a : A) :
    (quadraticKummerPolynomial a).derivative = 2 * X := by
  simp only [quadraticKummerPolynomial, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
  norm_num only [Nat.reduceSub, pow_one]
  rw [Polynomial.C_ofNat]
end Ladic
