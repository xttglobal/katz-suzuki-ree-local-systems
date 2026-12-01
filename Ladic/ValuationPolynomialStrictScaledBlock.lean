/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationPolynomialScaledBlock

/- Strict coefficient bounds for an entire binomial block, also after
an arbitrary integral polynomial factor. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false
variable {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

theorem valuationPolynomial_strictScaledBlock (v : Valuation K G)
    (a b scale : K) (N k : ℕ) (tail : K[X])
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hsb : v (scale * b) < 1)
    (htail : tail ∈ valuationPolynomialRing v) (i : ℕ) :
    v ((C scale * ((C a + C b * X ^ k) ^ N - (C a) ^ N) * tail).coeff i) < 1 := by
  let O := valuationPolynomialRing v
  let p : K[X] := C a + C b * X ^ k
  let Q : K[X] := X ^ k * (∑ j ∈ Finset.range N, p ^ j * (C a) ^ (N - 1 - j)) * tail
  have hX : X ^ k ∈ O := O.pow_mem (valuationPolynomialRing_X v) k
  have hA : C a ∈ O := valuationPolynomialRing_C v a ha
  have hP : p ∈ O := O.add_mem hA (O.mul_mem (valuationPolynomialRing_C v b hb) hX)
  have hsum : (∑ j ∈ Finset.range N, p ^ j * (C a) ^ (N - 1 - j)) ∈ O :=
    O.sum_mem fun j _ => O.mul_mem (O.pow_mem hP j) (O.pow_mem hA _)
  have hQ : Q ∈ O := O.mul_mem (O.mul_mem hX hsum) htail
  have he : p - C a = C b * X ^ k := by dsimp [p]; ring
  have hfactor : C scale * ((C a + C b * X ^ k) ^ N - (C a) ^ N) * tail =
      C (scale * b) * Q := by
    change C scale * (p ^ N - (C a) ^ N) * tail = _
    rw [← (Commute.all p (C a)).mul_geom_sum₂ N, he, map_mul]
    dsimp only [Q]
    ring
  rw [hfactor, coeff_C_mul, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hsb
    (valuationPolynomialRing_coeff v Q hQ i)

end Ladic
