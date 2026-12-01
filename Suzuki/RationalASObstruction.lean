/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticWittModel
import Suzuki.ASAlgebra
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! A rational Artin–Schreier solution of an integral phase lies in the
integrally closed base ring. In particular, a nonzero linear polynomial
has no rational Artin–Schreier solution.
-/

namespace Suzuki

open Polynomial

theorem as_solution_integral {A L : Type*} [CommRing A] [Nontrivial A]
    [CommRing L] [Algebra A L] (a : A) (x : L)
    (hx : x ^ 2 + x = algebraMap A L a) : IsIntegral A x := by
  refine ⟨asPolynomial a, asPolynomial_monic a, ?_⟩
  rw [asPolynomial_eval₂, hx, sub_self]

theorem fraction_AS_descends {A L : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field L] [Algebra A L] [IsFractionRing A L]
    (a : A) (x : L) (hx : x ^ 2 + x = algebraMap A L a) :
    ∃ p : A, algebraMap A L p = x ∧ p ^ 2 + p = a := by
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (as_solution_integral a x hx)
  refine ⟨p, hp, IsFractionRing.injective A L ?_⟩
  rw [map_add, map_pow, hp, hx]

variable {K : Type*} [Field K]

theorem rational_linear_not_AS (a : K) (ha : a ≠ 0) :
    ¬ ∃ x : RatFunc K, x ^ 2 + x = algebraMap K[X] (RatFunc K) (C a * X) := by
  rintro ⟨x, hx⟩
  obtain ⟨p, _, hp⟩ := fraction_AS_descends (C a * X) x hx
  exact polynomial_linear_not_AS a ha ⟨p, hp⟩

theorem asPolynomial_irreducible_of_not_AS (a : K)
    (ha : ¬ ∃ x : K, x ^ 2 + x = a) : Irreducible (asPolynomial a) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [asPolynomial_natDegree]
  · intro x hx
    apply ha
    refine ⟨x, sub_eq_zero.mp ?_⟩
    simpa only [IsRoot, eval, asPolynomial_eval₂, RingHom.id_apply] using hx

theorem rational_linear_AS_irreducible (a : K) (ha : a ≠ 0) :
    Irreducible (asPolynomial (algebraMap K[X] (RatFunc K) (C a * X))) :=
  asPolynomial_irreducible_of_not_AS _ (rational_linear_not_AS a ha)

end Suzuki
