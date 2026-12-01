/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.RationalASObstruction

/-! An odd-degree polynomial cannot be an Artin–Schreier coboundary,
even in the rational-function field. This supplies the irreducibility
test for the explicit curve at infinity.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K]

theorem polynomial_odd_degree_not_AS (p : K[X]) (hp : Odd p.natDegree) :
    ¬ ∃ r : K[X], r ^ 2 + r = p := by
  rintro ⟨r, hr⟩
  obtain ⟨d, hd⟩ := hp
  by_cases hz : r.natDegree = 0
  · have hle : (r ^ 2 + r).natDegree ≤ 0 :=
      (natDegree_add_le _ _).trans (by rw [natDegree_pow, hz]; norm_num)
    rw [hr] at hle
    omega
  · have hlt : r.natDegree < (r ^ 2).natDegree := by rw [natDegree_pow]; omega
    have he := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hr, natDegree_pow] at he
    omega

theorem rational_odd_degree_not_AS (p : K[X]) (hp : Odd p.natDegree) :
    ¬ ∃ r : RatFunc K, r ^ 2 + r = algebraMap K[X] (RatFunc K) p := by
  rintro ⟨r, hr⟩
  obtain ⟨s, _, hs⟩ := fraction_AS_descends p r hr
  exact polynomial_odd_degree_not_AS p hp ⟨s, hs⟩

theorem rational_odd_degree_AS_irreducible (p : K[X]) (hp : Odd p.natDegree) :
    Irreducible (asPolynomial (algebraMap K[X] (RatFunc K) p)) :=
  asPolynomial_irreducible_of_not_AS _ (rational_odd_degree_not_AS p hp)

end Suzuki
