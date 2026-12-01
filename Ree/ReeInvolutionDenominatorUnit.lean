/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.TowerInvolutionDenominatorSupport
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.CharP.Algebra

/-! A ring-level Weyl denominator criterion. The parameter is inverted,
and the tower equations force the denominator to be a unit, by testing
every maximal residue field. -/
noncomputable section
namespace Ree.CoordinateChange
set_option autoImplicit false

def reeInvolutionDenominator {A : Type*} [CommRing A] (n : ℕ)
    (r u v : A) : A :=
  (v ^ 2 - u * (r ^ (3 * h n) * r - u ^ (3 * h n))) ^ (3 * h n) +
    r * (r * u ^ (3 * h n) - v ^ (3 * h n) +
      (u * v - r * (r ^ (3 * h n) * r - u ^ (3 * h n)))) ^ (3 * h n)

theorem reeInvolutionDenominator_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (n : ℕ) (r u v : A) :
    f (reeInvolutionDenominator n r u v) =
      reeInvolutionDenominator n (f r) (f u) (f v) := by
  simp only [reeInvolutionDenominator, map_add, map_sub, map_mul, map_pow]

theorem reeInvolutionDenominator_eq_auxiliary₈ {K : Type*} [Field K] [CharP K 3]
    (n : ℕ) (S : K) (x : Coordinates K) (hx : IsSolution n S x) :
    reeInvolutionDenominator n x.R x.U x.V = auxiliary₈ n x := by
  rw [auxiliary₈, auxiliary₅_quadratic n S x hx,
    auxiliary₇, auxiliaryV_quadratic n S x hx]
  rfl

theorem reeInvolutionDenominator_isUnit {A : Type*} [CommRing A]
    [NoZeroDivisors A] [CharP A 3] (n : ℕ) (S r u v : A)
    (hr : r ^ q n - r = S)
    (hu : u ^ q n - u = r ^ h n * S)
    (hv : v ^ q n - v = r ^ (2 * h n) * S)
    (hS : IsUnit S) : IsUnit (reeInvolutionDenominator n r u v) := by
  by_contra hD
  have hproper : Ideal.span {reeInvolutionDenominator n r u v} ≠ ⊤ :=
    fun htop => hD (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hproper
  letI : M.IsMaximal := hM
  letI : Field (A ⧸ M) := Ideal.Quotient.field M
  let f : A →+* A ⧸ M := Ideal.Quotient.mk M
  letI : CharP (A ⧸ M) 3 := CharP.of_ringHom_of_ne_zero f 3 (by decide)
  let x : Coordinates (A ⧸ M) := ⟨f r, f u, f v⟩
  have hx : IsSolution n (f S) x := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [x, IsSolution, lang, map_sub, map_pow] using congrArg f hr
    · simpa only [x, lang, map_sub, map_pow, map_mul] using congrArg f hu
    · simpa only [x, lang, map_sub, map_pow, map_mul] using congrArg f hv
  have hn : auxiliary₈ n x ≠ 0 :=
    auxiliary₈_ne_zero_of_parameter_ne_zero n (f S) x hx (hS.map f).ne_zero
  apply hn
  rw [← reeInvolutionDenominator_eq_auxiliary₈ n (f S) x hx]
  change reeInvolutionDenominator n (f r) (f u) (f v) = 0
  rw [← reeInvolutionDenominator_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))

end Ree.CoordinateChange
