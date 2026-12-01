/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.Tower
import Mathlib.FieldTheory.Separable

/-! The additive polynomial defining the tower and its universal degree
and separability properties.
-/

namespace Suzuki

open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def additiveTowerPolynomial (n : ℕ) (s : R) : R[X] := X ^ q n + (X + C s)

theorem additiveTowerPolynomial_eval (n : ℕ) (s r : R) :
    (additiveTowerPolynomial n s).eval r = r ^ q n + r + s := by
  simp [additiveTowerPolynomial, add_assoc]

theorem additiveTowerPolynomial_aeval {S : Type*} [CommRing S] [Algebra R S]
    (n : ℕ) (s : R) (r : S) :
    aeval r (additiveTowerPolynomial n s) = r ^ q n + r + algebraMap R S s := by
  simp [additiveTowerPolynomial, add_assoc]

theorem additiveTowerPolynomial_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (s : R) :
    (additiveTowerPolynomial n s).map f = additiveTowerPolynomial n (f s) := by
  simp [additiveTowerPolynomial]

variable [Nontrivial R]

theorem additiveTowerPolynomial_monic (n : ℕ) (s : R) : (additiveTowerPolynomial n s).Monic := by
  apply (monic_X_pow _).add_of_left
  rw [degree_X_add_C, degree_X_pow]
  exact WithBot.coe_lt_coe.mpr (q_gt_one n)

theorem additiveTowerPolynomial_natDegree (n : ℕ) (s : R) :
    (additiveTowerPolynomial n s).natDegree = q n := by
  rw [additiveTowerPolynomial, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  simpa using q_gt_one n

variable [CharP R 2]

omit [Nontrivial R] in
theorem additiveTowerPolynomial_derivative (n : ℕ) (s : R) :
    derivative (additiveTowerPolynomial n s) = 1 := by
  simp [additiveTowerPolynomial, derivative_X_pow, q, CharTwo.two_eq_zero]

omit [Nontrivial R] in
theorem additiveTowerPolynomial_separable (n : ℕ) (s : R) :
    (additiveTowerPolynomial n s).Separable := by
  rw [separable_def, additiveTowerPolynomial_derivative]
  exact isCoprime_one_right

end Suzuki
