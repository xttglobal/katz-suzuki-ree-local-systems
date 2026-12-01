/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticASPresentation
import Suzuki.ASOddPolynomial
import Mathlib.FieldTheory.RatFunc.Valuation

/-! The explicit Artin–Schreier curve has monic odd-degree phase
`u^(h+1)+u^(2h+1)`. Its pole at infinity has exact order `2h+1`, and
its generic quadratic equation is irreducible.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K]

theorem quadraticASPolynomial_natDegree (n : ℕ) :
    (quadraticASPolynomial (K := K) n).natDegree = 2 * h n + 1 := by
  rw [quadraticASPolynomial, natDegree_add_eq_right_of_natDegree_lt,
    natDegree_X_pow]
  rw [natDegree_X_pow, natDegree_X_pow]
  have := h_pos n
  omega

theorem quadraticASPolynomial_monic (n : ℕ) :
    (quadraticASPolynomial (K := K) n).Monic := by
  rw [quadraticASPolynomial, add_comm]
  apply monic_X_pow_add
  rw [degree_X_pow]
  exact_mod_cast (by have := h_pos n; omega : h n + 1 < 2 * h n + 1)

theorem quadraticASPolynomial_ne_zero (n : ℕ) :
    quadraticASPolynomial (K := K) n ≠ 0 := (quadraticASPolynomial_monic n).ne_zero

theorem quadraticASPolynomial_odd_degree (n : ℕ) :
    Odd (quadraticASPolynomial (K := K) n).natDegree := by
  rw [quadraticASPolynomial_natDegree]
  exact ⟨h n, rfl⟩

theorem quadraticASPolynomial_rational_not_AS (n : ℕ) :
    ¬ ∃ v : RatFunc K, v ^ 2 + v =
      algebraMap K[X] (RatFunc K) (quadraticASPolynomial n) :=
  rational_odd_degree_not_AS _ (quadraticASPolynomial_odd_degree n)

theorem quadraticASPolynomial_generic_irreducible (n : ℕ) :
    Irreducible (asPolynomial
      (algebraMap K[X] (RatFunc K) (quadraticASPolynomial n))) :=
  rational_odd_degree_AS_irreducible _ (quadraticASPolynomial_odd_degree n)

@[implicit_reducible] noncomputable def quadraticASGenericField (n : ℕ) :
    Field (ASAlgebra (algebraMap K[X] (RatFunc K) (quadraticASPolynomial n))) := by
  letI : Fact (Irreducible (asPolynomial
      (algebraMap K[X] (RatFunc K) (quadraticASPolynomial n)))) :=
    ⟨quadraticASPolynomial_generic_irreducible n⟩
  infer_instance

theorem quadraticASPolynomial_inftyValuation (n : ℕ) :
    @RatFunc.inftyValuation K _ (Classical.decEq _)
      (algebraMap K[X] (RatFunc K) (quadraticASPolynomial n)) =
      WithZero.exp (2 * (h n : ℤ) + 1) := by
  classical
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial K (quadraticASPolynomial_ne_zero n),
    quadraticASPolynomial_natDegree]
  norm_cast

end Suzuki
