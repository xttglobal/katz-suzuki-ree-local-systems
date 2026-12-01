/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.PrimeASFractionDescent
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.Linarith

noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem cubicPrimeToDegree_no_rational_solution (f : K[X])
    (hpos : 0 < f.natDegree) (hprime : ¬ 3 ∣ f.natDegree) :
    ¬ ∃ x : RatFunc K, x ^ 3 - x = algebraMap K[X] (RatFunc K) f := by
  rintro ⟨x, hx⟩
  obtain ⟨r, _, hr⟩ := primeASFraction_descends 3 f x hx
  by_cases hd : r.natDegree = 0
  · have hc := eq_C_of_natDegree_eq_zero hd
    have hz : (r ^ 3 - r).natDegree = 0 := by
      rw [hc, ← C_pow, ← C_sub, natDegree_C]
    rw [hr] at hz
    omega
  · have hlt : r.natDegree < (r ^ 3).natDegree := by
      rw [natDegree_pow]
      omega
    have hnd : (r ^ 3 - r).natDegree = 3 * r.natDegree := by
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_pow]
    apply hprime
    rw [← hr, hnd]
    exact dvd_mul_right 3 r.natDegree

theorem cubicPrimeToDegree_generic_irreducible (f : K[X])
    (hpos : 0 < f.natDegree) (hprime : ¬ 3 ∣ f.natDegree) :
    Irreducible (primeASPolynomial 3 (algebraMap K[X] (RatFunc K) f)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [primeASPolynomial_natDegree]
  · intro x hx
    apply cubicPrimeToDegree_no_rational_solution f hpos hprime
    refine ⟨x, sub_eq_zero.mp ?_⟩
    simpa only [IsRoot, eval, primeASPolynomial_eval₂, RingHom.id_apply] using hx

end Ladic
