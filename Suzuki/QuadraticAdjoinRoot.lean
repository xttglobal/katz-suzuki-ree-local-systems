/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Normal forms and uniqueness for any monic quadratic quotient over a
nontrivial commutative ring.
-/

namespace Suzuki

open Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R]

theorem quadraticAdjoinRoot_exists (f : R[X]) (hm : f.Monic) (hd : f.natDegree = 2)
    (x : AdjoinRoot f) :
    ∃ a b : R, x = algebraMap R (AdjoinRoot f) a * AdjoinRoot.root f +
      algebraMap R (AdjoinRoot f) b := by
  letI : Nontrivial (AdjoinRoot f) := by
    refine ⟨⟨AdjoinRoot.mk f 1, 0, ?_⟩⟩
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hm one_ne_zero (by rw [natDegree_one, hd]; decide)
  obtain ⟨p, hp, hx⟩ := (AdjoinRoot.powerBasis' hm).exists_eq_aeval x
  have hp' : p.natDegree ≤ 1 := by
    change p.natDegree < f.natDegree at hp
    omega
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp'
  exact ⟨a, b, by simpa only [map_add, map_mul, aeval_C, aeval_X,
    AdjoinRoot.powerBasis'_gen] using hx⟩

omit [Nontrivial R] in
theorem quadraticAdjoinRoot_linear_eq_zero (f : R[X]) (hm : f.Monic)
    (hd : f.natDegree = 2) (a b : R)
    (hh : algebraMap R (AdjoinRoot f) a * AdjoinRoot.root f +
      algebraMap R (AdjoinRoot f) b = 0) : a = 0 ∧ b = 0 := by
  have hp : C a * X + C b = (0 : R[X]) := by
    by_contra hp
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hm hp
      (by rw [hd]; exact (natDegree_lt_iff_degree_lt hp).mpr degree_linear_lt)
    simpa only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      ← AdjoinRoot.algebraMap_eq] using hh
  exact ⟨by simpa using congrArg (fun p : R[X] => p.coeff 1) hp,
    by simpa using congrArg (fun p : R[X] => p.coeff 0) hp⟩

theorem quadraticAdjoinRoot_root_ne_zero (f : R[X]) (hm : f.Monic)
    (hd : f.natDegree = 2) : AdjoinRoot.root f ≠ 0 := by
  intro hh
  have hlinear : algebraMap R (AdjoinRoot f) 1 * AdjoinRoot.root f +
      algebraMap R (AdjoinRoot f) 0 = 0 := by simpa only [map_one, map_zero, one_mul, add_zero] using hh
  exact one_ne_zero (quadraticAdjoinRoot_linear_eq_zero f hm hd 1 0 hlinear).1

end Suzuki
