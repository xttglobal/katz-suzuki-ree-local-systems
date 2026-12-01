/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASAlgebra
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-! Rational solutions of a monic Artin--Schreier equation descend to
the integrally closed polynomial base. -/
@[expose] public noncomputable section
namespace Ladic
open Polynomial

theorem primeASSolution_integral (p : ℕ) [Fact p.Prime]
    {A L : Type*} [CommRing A] [Nontrivial A] [CommRing L] [Algebra A L]
    (a : A) (x : L) (hx : x ^ p - x = algebraMap A L a) : IsIntegral A x := by
  refine ⟨primeASPolynomial p a, primeASPolynomial_monic p a, ?_⟩
  rw [primeASPolynomial_eval₂, hx, sub_self]

theorem primeASFraction_descends (p : ℕ) [Fact p.Prime]
    {A L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    (a : A) (x : L) (hx : x ^ p - x = algebraMap A L a) :
    ∃ r : A, algebraMap A L r = x ∧ r ^ p - r = a := by
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (primeASSolution_integral p a x hx)
  refine ⟨r, hr, IsFractionRing.injective A L ?_⟩
  rw [map_sub, map_pow, hr, hx]

theorem primeASRational_solution_iff_polynomial (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] (f : K[X]) :
    (∃ x : RatFunc K, x ^ p - x = algebraMap K[X] (RatFunc K) f) ↔
      ∃ r : K[X], r ^ p - r = f := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨r, _, hr⟩ := primeASFraction_descends p f x hx
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨algebraMap K[X] (RatFunc K) r, ?_⟩
    rw [← map_pow, ← map_sub, hr]

end Ladic
