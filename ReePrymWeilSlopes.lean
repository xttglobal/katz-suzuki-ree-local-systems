/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymInfinity
import Mathlib.Analysis.Complex.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Extremality of the point count and the Newton slopes of the Prym.
The geometric inputs are the Weil absolute values and the point-count
trace formula for a double cover and its Prym. -/
noncomputable section
namespace Ree.DefiningField
open Finset
set_option autoImplicit false

/-- Equality at the positive endpoint of the Weil trace bound forces
every eigenvalue, with multiplicity, to be the same real number. -/
theorem weil_eigenvalues_of_maximal_trace {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (r : ℝ) (norms : ∀ i, ‖w i‖ = r)
    (traceSum : ∑ i, w i = (Fintype.card ι : ℂ) * r) : ∀ i, w i = (r : ℂ) := by
  classical
  have realSum := congrArg Complex.re traceSum
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
    Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero] at realSum
  have nonneg (i : ι) : 0 ≤ r - (w i).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (norms i))
  have zeros : ∑ i, (r - (w i).re) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, realSum, sub_self]
  intro i
  have re : (w i).re = r := by
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp zeros i (mem_univ i)
    exact (sub_eq_zero.mp h).symm
  have im := Complex.abs_re_eq_norm.mp (show |(w i).re| = ‖w i‖ by
    rw [re, ← norms i, abs_of_nonneg (norm_nonneg _)])
  exact Complex.ext (by simpa using re) (by simpa using im)

/-- For a Prym over F_(q^m), an extremal count over its degree-4M
extension determines all Frobenius powers in the number field of the
Weil roots, through any complex embedding. -/
theorem prym_weil_powers {K : Type*} [Field K] (embed : K →+* ℂ)
    (n m M : ℕ) (α : Fin (2 * D n) → K)
    (weil : ∀ i, ‖(embed (α i))^(4*M)‖ = (q n : ℝ)^(2*m*M))
    (traceSum : ∑ i, (embed (α i))^(4*M) = 2*(D n : ℂ)*(q n : ℂ)^(2*m*M)) :
    ∀ i, (α i)^(4*M) = (q n : K)^(2*m*M) := by
  have h := weil_eigenvalues_of_maximal_trace (fun i => (embed (α i))^(4*M))
    ((q n : ℝ)^(2*m*M)) weil (by simpa using traceSum)
  intro i
  apply embed.injective
  simpa using h i

/-- The valuation identity gives slope 1/2 after normalization by
the size of the field of definition, at every place above three. -/
theorem prym_valuation_slope_half {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (n m M : ℕ) (pos : 0 < M) (α : K)
    (power : α^(4*M) = (q n : K)^(2*m*M)) :
    (v α)^2 = (v (q n : K))^m := by
  have h := congrArg v power
  simp only [map_pow] at h
  apply (pow_left_inj₀ zero_le zero_le (show 2*M ≠ 0 by omega)).mp
  simpa only [← pow_mul, show 2*(2*M) = 4*M by omega,
    show m*(2*M) = 2*m*M by ring] using h

end Ree.DefiningField
