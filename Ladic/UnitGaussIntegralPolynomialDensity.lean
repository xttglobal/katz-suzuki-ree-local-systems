/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationPolynomialUnitGaussCompletion
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Polynomial.Lifts

/-! Every integral element of the unit Gauss completion can be approximated
arbitrarily closely by a polynomial over the original valuation ring. This
is the density input for identifying the norm reduction with the original
residue polynomial ring. -/
noncomputable section
namespace Ladic
open Polynomial UniformSpace
set_option autoImplicit false
variable {K : Type} [Field K] (v : Valuation K NNReal)

theorem polynomialUnitGaussEmbedding_norm_le_one_iff (f : K[X]) :
    ‖polynomialUnitGaussEmbedding v f‖ ≤ 1 ↔ ∀ i : ℕ, v (f.coeff i) ≤ 1 := by
  rw [polynomialUnitGaussEmbedding_norm]
  constructor
  · intro hf i
    have h := (f.le_gaussNorm (valuationRealAbsoluteValue v)
      (by norm_num : (0 : ℝ) ≤ 1) i).trans hf
    simp only [one_pow, mul_one] at h
    change (v (f.coeff i) : ℝ) ≤ 1 at h
    exact_mod_cast h
  · intro hf
    obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm (valuationRealAbsoluteValue v) 1
    rw [hi, one_pow, mul_one]
    change (v (f.coeff i) : ℝ) ≤ 1
    exact_mod_cast hf i

theorem polynomialUnitGaussEmbedding_norm_lt_one_iff (f : K[X]) :
    ‖polynomialUnitGaussEmbedding v f‖ < 1 ↔ ∀ i : ℕ, v (f.coeff i) < 1 := by
  constructor
  · intro hf i
    rw [polynomialUnitGaussEmbedding_norm] at hf
    have h := (f.le_gaussNorm (valuationRealAbsoluteValue v)
      (by norm_num : (0 : ℝ) ≤ 1) i).trans_lt hf
    simp only [one_pow, mul_one] at h
    change (v (f.coeff i) : ℝ) < 1 at h
    exact_mod_cast h
  · exact polynomialUnitGaussEmbedding_strict v f

theorem polynomialUnitGaussEmbedding_approximation
    (x : unitGaussCompletion v) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ f : K[X], ‖x - polynomialUnitGaussEmbedding v f‖ < epsilon := by
  obtain ⟨f, hf⟩ := Completion.denseRange_coe.exists_dist_lt x hepsilon
  refine ⟨f.ofAbs, ?_⟩
  change ‖x - (f : Completion (unitGaussPolynomial v))‖ < epsilon
  simpa only [dist_eq_norm] using hf

theorem unitGaussIntegralPolynomial_approximation
    (x : unitGaussCompletion v) (hx : ‖x‖ ≤ 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ f : v.valuationSubring[X],
      ‖x - polynomialUnitGaussEmbedding v
        (f.map v.valuationSubring.subtype)‖ < epsilon := by
  obtain ⟨p, hp⟩ := polynomialUnitGaussEmbedding_approximation v x
    (min epsilon 1) (lt_min hepsilon (by norm_num))
  have hpone : ‖x - polynomialUnitGaussEmbedding v p‖ < 1 :=
    hp.trans_le (min_le_right _ _)
  have hpnorm : ‖polynomialUnitGaussEmbedding v p‖ ≤ 1 := by
    have h := unitGaussCompletion_norm_nonarchimedean v x
      (polynomialUnitGaussEmbedding v p - x)
    have he : x + (polynomialUnitGaussEmbedding v p - x) =
        polynomialUnitGaussEmbedding v p := by abel
    rw [he, norm_sub_rev] at h
    exact h.trans (max_le hx hpone.le)
  have hcoeff := (polynomialUnitGaussEmbedding_norm_le_one_iff v p).mp hpnorm
  have hlift : p ∈ Polynomial.lifts v.valuationSubring.subtype := by
    apply (Polynomial.lifts_iff_coeff_lifts p).mpr
    intro i
    exact ⟨⟨p.coeff i, hcoeff i⟩, rfl⟩
  obtain ⟨f, hf⟩ := (Polynomial.mem_lifts p).mp hlift
  refine ⟨f, ?_⟩
  rw [hf]
  exact hp.trans_le (min_le_left _ _)

end Ladic
