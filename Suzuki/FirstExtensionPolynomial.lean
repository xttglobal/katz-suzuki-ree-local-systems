/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.LocalField
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! The first additive extension is obtained from an Eisenstein polynomial
in `T=1/R`: `T^q + u*T^(q-1) + u`, where `u=1/s`. Irreducibility is proved
over the power series ring and its Laurent fraction field, without assuming
a root or an extension degree.
-/

namespace Suzuki

open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def reciprocalTowerPolynomial (n : ℕ) (u : R) : R[X] :=
  X ^ q n + C u * (X ^ (q n - 1) + 1)

theorem reciprocalTowerPolynomial_map {S : Type*} [CommRing S] (f : R →+* S)
    (n : ℕ) (u : R) :
    (reciprocalTowerPolynomial n u).map f = reciprocalTowerPolynomial n (f u) := by
  simp [reciprocalTowerPolynomial]

theorem reciprocalTowerPolynomial_eval (n : ℕ) (u t : R) :
    (reciprocalTowerPolynomial n u).eval t = t ^ q n + u * (t ^ (q n - 1) + 1) := by
  simp [reciprocalTowerPolynomial]

theorem reciprocalTowerPolynomial_eval_zero (n : ℕ) (u : R) :
    (reciprocalTowerPolynomial n u).eval 0 = u := by
  rw [reciprocalTowerPolynomial_eval]
  simp [zero_pow (by have := q_gt_one n; omega : q n ≠ 0),
    zero_pow (by have := q_gt_one n; omega : q n - 1 ≠ 0)]

variable [Nontrivial R]

theorem reciprocalTowerPolynomial_lower_degree (n : ℕ) (u : R) :
    (C u * (X ^ (q n - 1) + 1)).natDegree < (X ^ q n : R[X]).natDegree := by
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  simp only [natDegree_X_pow, natDegree_one, max_eq_left (Nat.zero_le _)]
  have := q_gt_one n
  omega

theorem reciprocalTowerPolynomial_monic (n : ℕ) (u : R) :
    (reciprocalTowerPolynomial n u).Monic :=
  (monic_X_pow _).add_of_left (degree_lt_degree (reciprocalTowerPolynomial_lower_degree n u))

theorem reciprocalTowerPolynomial_natDegree (n : ℕ) (u : R) :
    (reciprocalTowerPolynomial n u).natDegree = q n := by
  rw [reciprocalTowerPolynomial,
    natDegree_add_eq_left_of_natDegree_lt (reciprocalTowerPolynomial_lower_degree n u),
    natDegree_X_pow]

section Local

variable (k : Type*) [Field k]

theorem reciprocalTowerPolynomial_eisenstein (n : ℕ) :
    (reciprocalTowerPolynomial n (PowerSeries.X : PowerSeries k)).IsEisensteinAt
      (Ideal.span {PowerSeries.X}) := by
  apply (reciprocalTowerPolynomial_monic n _).isEisensteinAt_of_mem_of_notMem
    PowerSeries.span_X_isPrime.ne_top
  · intro j hj
    rw [reciprocalTowerPolynomial_natDegree] at hj
    rw [Ideal.mem_span_singleton, reciprocalTowerPolynomial, coeff_add, coeff_X_pow,
      if_neg (ne_of_lt hj), zero_add, coeff_C_mul]
    exact dvd_mul_right _ _
  · rw [coeff_zero_eq_eval_zero, reciprocalTowerPolynomial_eval_zero,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro hh
    have hh₁ := hh 1 (by decide)
    simp at hh₁

theorem reciprocalTowerPolynomial_irreducible_integral (n : ℕ) :
    Irreducible (reciprocalTowerPolynomial n (PowerSeries.X : PowerSeries k)) := by
  apply (reciprocalTowerPolynomial_eisenstein k n).irreducible
    PowerSeries.span_X_isPrime (reciprocalTowerPolynomial_monic n _).isPrimitive
  rw [reciprocalTowerPolynomial_natDegree]
  exact (q_gt_one n).trans_le' (by decide)

theorem reciprocalTowerPolynomial_irreducible (n : ℕ) :
    Irreducible (reciprocalTowerPolynomial n (localParameter k)) := by
  have hm := reciprocalTowerPolynomial_monic n (PowerSeries.X : PowerSeries k)
  have hirr := (hm.irreducible_iff_irreducible_map_fraction_map (K := LaurentSeries k)).mp
      (reciprocalTowerPolynomial_irreducible_integral k n)
  simpa only [reciprocalTowerPolynomial_map, localParameter, seriesInclusion] using hirr

end Local
end Suzuki
