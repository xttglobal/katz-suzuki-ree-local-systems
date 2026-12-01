/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Finite-point valuations detect the denominator of a rational
function. Boundedness away from zero forces a Laurent polynomial. -/
noncomputable section
namespace Ladic
open Polynomial IsDedekindDomain
open scoped WithZero
set_option autoImplicit false
variable {K : Type*} [Field K]

def rationalFinitePointPrime (a : K) : HeightOneSpectrum K[X] where
  asIdeal := Ideal.span {X - C a}
  isPrime := by
    rw [Ideal.span_singleton_prime]
    exacts [prime_X_sub_C a, X_sub_C_ne_zero a]
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact X_sub_C_ne_zero a

theorem rationalFinitePointPrime_mem (a : K) (p : K[X]) :
    p ∈ (rationalFinitePointPrime a).asIdeal ↔ p.eval a = 0 := by
  change p ∈ Ideal.span {X - C a} ↔ _
  rw [Ideal.mem_span_singleton, dvd_iff_isRoot, Polynomial.IsRoot.def]

def rationalFinitePointValuation (a : K) : Valuation (RatFunc K) ℤᵐ⁰ :=
  (rationalFinitePointPrime a).valuation (RatFunc K)

instance rationalFinitePointValuation_trivial (a : K) :
    (rationalFinitePointValuation a).IsTrivialOn K where
  eq_one c hc := by
    change (rationalFinitePointPrime a).valuation (RatFunc K) (RatFunc.C c) = 1
    rw [← RatFunc.algebraMap_C]
    apply ((rationalFinitePointPrime a).valuation_eq_one_iff_notMem
      (K := RatFunc K)).mpr
    rw [rationalFinitePointPrime_mem]
    simpa using hc

theorem rationalFinitePointValuation_X (a : K) (ha : a ≠ 0) :
    rationalFinitePointValuation a RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X]
  change (rationalFinitePointPrime a).valuation (RatFunc K)
    (algebraMap K[X] (RatFunc K) X) = 1
  apply ((rationalFinitePointPrime a).valuation_eq_one_iff_notMem
    (K := RatFunc K)).mpr
  rw [rationalFinitePointPrime_mem]
  simpa using ha

theorem rationalFinitePointValuation_bounded_iff (a : K) (x : RatFunc K) :
    rationalFinitePointValuation a x ≤ 1 ↔ x.denom.eval a ≠ 0 := by
  have hcop : x.denom ∈ (rationalFinitePointPrime a).asIdeal →
      x.num ∉ (rationalFinitePointPrime a).asIdeal := by
    intro hd
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem
      (RatFunc.isCoprime_num_denom x).symm hd
  conv_lhs => rw [← RatFunc.num_div_denom x]
  exact ((rationalFinitePointPrime a).valuation_div_le_one_iff
    (RatFunc K) x.num x.denom_ne_zero hcop).trans
      (not_congr (rationalFinitePointPrime_mem a x.denom))

theorem rationalFunction_bounded_nonzero_points_is_Laurent [IsAlgClosed K]
    (x : RatFunc K)
    (hx : ∀ a : K, a ≠ 0 → rationalFinitePointValuation a x ≤ 1) :
    ∃ p : K[X], ∃ m : ℕ,
      x = algebraMap K[X] (RatFunc K) p / RatFunc.X ^ m := by
  have hroots : ∀ a ∈ x.denom.roots, a = 0 := by
    intro a ha
    by_contra ha0
    exact ((rationalFinitePointValuation_bounded_iff a x).mp (hx a ha0))
      (Polynomial.isRoot_of_mem_roots ha)
  have hden : x.denom = X ^ x.denom.roots.card := by
    rw [(IsAlgClosed.splits x.denom).eq_prod_roots_of_monic (RatFunc.monic_denom x),
      Multiset.eq_replicate_card.mpr hroots]
    simp
  refine ⟨x.num, x.denom.roots.card, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom x, hden]
  simp only [map_pow, RatFunc.algebraMap_X]

end Ladic
