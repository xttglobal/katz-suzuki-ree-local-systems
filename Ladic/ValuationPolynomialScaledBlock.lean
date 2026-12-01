/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

/- Coefficient integrality of an entire scaled binomial block, rather
than a list of truncation coefficients. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false
variable {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

def valuationPolynomialRing (v : Valuation K G) : Subring K[X] :=
  Polynomial.liftsRing v.valuationSubring.subtype

theorem valuationPolynomialRing_C (v : Valuation K G) (a : K) (ha : v a ≤ 1) :
    C a ∈ valuationPolynomialRing v := by
  refine ⟨C (⟨a, ha⟩ : v.valuationSubring), ?_⟩
  simp

theorem valuationPolynomialRing_X (v : Valuation K G) :
    (X : K[X]) ∈ valuationPolynomialRing v := by
  refine ⟨(X : v.valuationSubring[X]), ?_⟩
  simp

theorem valuationPolynomialRing_coeff (v : Valuation K G) (p : K[X])
    (hp : p ∈ valuationPolynomialRing v) (i : ℕ) : v (p.coeff i) ≤ 1 := by
  obtain ⟨f, hf⟩ := hp
  rw [← hf]
  change v ((f.map v.valuationSubring.subtype).coeff i) ≤ 1
  rw [coeff_map]
  exact (f.coeff i).property

theorem valuationPolynomialRing_scaledBlock (v : Valuation K G)
    (a b scale : K) (N k : ℕ) (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hsb : v (scale * b) ≤ 1) :
    C scale * ((C a + C b * X ^ k) ^ N - (C a) ^ N) ∈
      valuationPolynomialRing v := by
  let O := valuationPolynomialRing v
  let p : K[X] := C a + C b * X ^ k
  have hX : X ^ k ∈ O := O.pow_mem (valuationPolynomialRing_X v) k
  have hA : C a ∈ O := valuationPolynomialRing_C v a ha
  have hP : p ∈ O := O.add_mem hA (O.mul_mem (valuationPolynomialRing_C v b hb) hX)
  have hsum : (∑ i ∈ Finset.range N, p ^ i * (C a) ^ (N - 1 - i)) ∈ O := by
    exact O.sum_mem fun i _ => O.mul_mem (O.pow_mem hP i) (O.pow_mem hA _)
  have he : p - C a = C b * X ^ k := by dsimp [p]; ring
  rw [← (Commute.all p (C a)).mul_geom_sum₂ N, he]
  have haeq : C scale * (C b * X ^ k *
      ∑ i ∈ Finset.range N, p ^ i * (C a) ^ (N - 1 - i)) =
      (C (scale * b) * X ^ k) *
        ∑ i ∈ Finset.range N, p ^ i * (C a) ^ (N - 1 - i) := by
    rw [map_mul]
    ring
  rw [haeq]
  exact O.mul_mem (O.mul_mem (valuationPolynomialRing_C v (scale * b) hsb) hX) hsum

end Ladic
