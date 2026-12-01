/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.LaurentStrideDecomposition
import Mathlib.RingTheory.AdjoinRoot

noncomputable section
namespace Ladic
open Polynomial
open scoped BigOperators
set_option autoImplicit false
variable {K : Type*} [Field K]

def laurentStridePolynomial (d : ℕ) : (LaurentSeries K)[X] :=
  X ^ d - C (HahnSeries.single (1 : ℤ) (1 : K))

theorem laurentStridePolynomial_root (d : ℕ) (hd : 0 < d) :
    (laurentStridePolynomial (K := K) d).eval₂ (laurentStrideScale d hd)
      (HahnSeries.single (1 : ℤ) (1 : K)) = 0 := by
  simp only [laurentStridePolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
    laurentStrideScale_single, HahnSeries.single_pow, one_pow]
  simp

def laurentStrideRootMap (d : ℕ) (hd : 0 < d) :
    AdjoinRoot (laurentStridePolynomial (K := K) d) →+* LaurentSeries K :=
  AdjoinRoot.lift (laurentStrideScale d hd) (HahnSeries.single (1 : ℤ) (1 : K))
    (laurentStridePolynomial_root d hd)

theorem laurentStrideRootMap_root (d : ℕ) (hd : 0 < d) :
    laurentStrideRootMap (K := K) d hd (AdjoinRoot.root (laurentStridePolynomial d)) =
      HahnSeries.single (1 : ℤ) (1 : K) := AdjoinRoot.lift_root _

theorem laurentStrideRootMap_of (d : ℕ) (hd : 0 < d) (x : LaurentSeries K) :
    laurentStrideRootMap d hd (AdjoinRoot.of (laurentStridePolynomial d) x) =
      laurentStrideScale d hd x := AdjoinRoot.lift_of _

theorem laurentStrideRootMap_surjective (d : ℕ) (hd : 0 < d) :
    Function.Surjective (laurentStrideRootMap (K := K) d hd) := by
  intro x
  refine ⟨∑ i : Fin d, (AdjoinRoot.root (laurentStridePolynomial d)) ^ i.val *
    AdjoinRoot.of (laurentStridePolynomial d) (laurentStridePart d hd (i.val : ℤ) x), ?_⟩
  rw [map_sum]
  simp only [map_mul, map_pow, laurentStrideRootMap_root, laurentStrideRootMap_of,
    HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  exact laurentStrideDecomposition d hd x

def laurentStrideRootEquiv (d : ℕ) (hd : 0 < d)
    [Fact (Irreducible (laurentStridePolynomial (K := K) d))] :
    AdjoinRoot (laurentStridePolynomial (K := K) d) ≃+* LaurentSeries K :=
  RingEquiv.ofBijective (laurentStrideRootMap d hd)
    ⟨RingHom.injective _, laurentStrideRootMap_surjective d hd⟩

end Ladic
