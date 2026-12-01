/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

/-! A small common Eisenstein polynomial for Laurent tower degrees. The proof
follows the Suzuki reciprocal-polynomial argument, without importing its
phase and stationary-chart dependencies. -/

namespace Ladic

open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def eisensteinPerturbation (m : ℕ) (z : R) (P : R[X]) : R[X] :=
  X ^ m - C z * P

theorem eisensteinPerturbation_map {A : Type*} [CommRing A] (f : R →+* A)
    (m : ℕ) (z : R) (P : R[X]) :
    (eisensteinPerturbation m z P).map f = eisensteinPerturbation m (f z) (P.map f) := by
  simp only [eisensteinPerturbation, Polynomial.map_sub, Polynomial.map_pow,
    map_X, Polynomial.map_mul, map_C]

variable [Nontrivial R]

theorem eisensteinPerturbation_monic (m : ℕ) (z : R) (P : R[X]) (hP : P.natDegree < m) :
    (eisensteinPerturbation m z P).Monic := by
  apply (monic_X_pow m).sub_of_left
  apply degree_lt_degree
  simpa only [natDegree_X_pow] using (natDegree_C_mul_le z P).trans_lt hP

theorem eisensteinPerturbation_natDegree (m : ℕ) (z : R) (P : R[X])
    (hP : P.natDegree < m) : (eisensteinPerturbation m z P).natDegree = m := by
  rw [eisensteinPerturbation, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  simpa only [natDegree_X_pow] using (natDegree_C_mul_le z P).trans_lt hP

section Laurent

variable (k : Type*) [Field k] (m : ℕ) (P : (PowerSeries k)[X])
    (hP : P.natDegree < m) (hP0 : P.coeff 0 = 1)

include hP hP0

theorem eisensteinPerturbation_isEisenstein :
    (eisensteinPerturbation m (PowerSeries.X : PowerSeries k) P).IsEisensteinAt
      (Ideal.span {PowerSeries.X}) := by
  apply (eisensteinPerturbation_monic m _ P hP).isEisensteinAt_of_mem_of_notMem
    PowerSeries.span_X_isPrime.ne_top
  · intro j hj
    rw [eisensteinPerturbation_natDegree m _ P hP] at hj
    rw [Ideal.mem_span_singleton, eisensteinPerturbation, coeff_sub, coeff_X_pow,
      if_neg (ne_of_lt hj), zero_sub, coeff_C_mul]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  · have hm : 0 < m := (Nat.zero_le _).trans_lt hP
    rw [eisensteinPerturbation, coeff_sub, coeff_X_pow, if_neg hm.ne,
      coeff_C_mul, hP0, mul_one, zero_sub, Ideal.neg_mem_iff,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro hh
    have he := hh 1 (by decide)
    simp at he

theorem eisensteinPerturbation_irreducible :
    Irreducible (eisensteinPerturbation m
      (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X)
      (P.map (algebraMap (PowerSeries k) (LaurentSeries k)))) := by
  have hm := eisensteinPerturbation_monic m (PowerSeries.X : PowerSeries k) P hP
  have hi := (eisensteinPerturbation_isEisenstein k m P hP hP0).irreducible
    PowerSeries.span_X_isPrime hm.isPrimitive
    (by rw [eisensteinPerturbation_natDegree m _ P hP]; exact (Nat.zero_le _).trans_lt hP)
  have hi' := (hm.irreducible_iff_irreducible_map_fraction_map (K := LaurentSeries k)).mp hi
  simpa only [eisensteinPerturbation_map] using hi'

end Laurent

/-- Inverting a generator does not change its generated intermediate field. -/
theorem adjoin_inverse {B K : Type*} [Field B] [Field K] [Algebra B K] (x : K) :
    IntermediateField.adjoin B ({x⁻¹} : Set K) = IntermediateField.adjoin B ({x} : Set K) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    exact (IntermediateField.adjoin B {x}).inv_mem (IntermediateField.mem_adjoin_simple_self B x)
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using (IntermediateField.adjoin B {x⁻¹}).inv_mem
      (IntermediateField.mem_adjoin_simple_self B x⁻¹)

end Ladic
