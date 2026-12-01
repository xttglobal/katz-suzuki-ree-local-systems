/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartFlatness
import Mathlib.RingTheory.Polynomial.Quotient

/-! Finite thickenings of the bounded disc. For each positive-depth
parameter, every quotient is the polynomial ring over the corresponding
quotient of the coefficient valuation ring. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic
variable {L : Type} [Field L] (v : Valuation L NNReal)

def integralDiscPolynomial : v.valuationSubring[X] →+* integralGauss v :=
  ((polynomialUnitGaussEmbedding v).comp (mapRingHom v.valuationSubring.subtype)).codRestrict
    (integralGauss v) fun p => by
      apply (polynomialUnitGaussEmbedding_norm_le_one_iff v _).mpr
      intro j
      change v ((p.map v.valuationSubring.subtype).coeff j) ≤ 1
      rw [coeff_map]
      exact (p.coeff j).property

theorem gauss_mem_parameter_power (π : L) (nz : π ≠ 0) (small : v π < 1)
    (n : ℕ) (x : integralGauss v) :
    x ∈ (Ideal.span {gaussUniformizer v π small})^n ↔
      ‖(x : unitGaussCompletion v)‖ ≤ (v π : ℝ)^n := by
  let f := (polynomialUnitGaussEmbedding v).comp (Polynomial.C : L →+* L[X])
  have cn (c : L) : ‖f c‖ = (v c : ℝ) := by
    change ‖polynomialUnitGaussEmbedding v (C c)‖ = _
    rw [polynomialUnitGaussEmbedding_norm, gaussNorm_C]
    rfl
  have pos : 0 < ((v π : ℝ)^n) := pow_pos (by exact_mod_cast v.pos_iff.mpr nz) _
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    change ‖(f π)^n * (y : unitGaussCompletion v)‖ ≤ _
    rw [← map_pow]
    calc
      _ ≤ ‖f (π^n)‖ * ‖(y : unitGaussCompletion v)‖ := norm_mul_le _ _
      _ ≤ ‖f (π^n)‖ * 1 := mul_le_mul_of_nonneg_left y.property (norm_nonneg _)
      _ = _ := by rw [mul_one, cn, map_pow, NNReal.coe_pow]
  · intro hx
    let y := f (π^n)⁻¹ * (x : unitGaussCompletion v)
    have bound : ‖y‖ ≤ 1 := by
      calc
        ‖y‖ ≤ ‖f (π^n)⁻¹‖ * ‖(x : unitGaussCompletion v)‖ := norm_mul_le _ _
        _ ≤ ‖f (π^n)⁻¹‖ * (v π : ℝ)^n := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ = 1 := by rw [cn, map_inv₀, map_pow, NNReal.coe_inv, NNReal.coe_pow, inv_mul_cancel₀ pos.ne']
    refine ⟨⟨y,bound⟩, Subtype.ext ?_⟩
    change (x : unitGaussCompletion v) = (f π)^n * (f (π^n)⁻¹ * x)
    rw [← map_pow, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ nz), map_one, one_mul]

def gaussPolynomialReduction (π : L) (small : v π < 1) (n : ℕ) :=
  (Ideal.Quotient.mk ((Ideal.span {gaussUniformizer v π small})^n)).comp (integralDiscPolynomial v)

theorem gaussPolynomialReduction_surjective (π : L) (nz : π ≠ 0) (small : v π < 1) (n : ℕ) :
    Function.Surjective (gaussPolynomialReduction v π small n) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p,hp⟩ := unitGaussIntegralPolynomial_approximation v (x : unitGaussCompletion v)
    x.property ((v π : ℝ)^n) (pow_pos (by exact_mod_cast v.pos_iff.mpr nz) _)
  refine ⟨p, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ?_⟩
  apply (gauss_mem_parameter_power v π nz small n _).mpr
  change ‖polynomialUnitGaussEmbedding v (p.map v.valuationSubring.subtype) - (x : unitGaussCompletion v)‖ ≤ _
  rw [norm_sub_rev]
  exact hp.le

theorem gaussPolynomialReduction_kernel (π : L) (nz : π ≠ 0) (small : v π < 1) (n : ℕ) :
    RingHom.ker (gaussPolynomialReduction v π small n) =
      Ideal.map Polynomial.C ((Ideal.span {(⟨π,small.le⟩ : v.valuationSubring)})^n) := by
  ext p
  rw [Ideal.mem_map_C_iff, RingHom.mem_ker]
  change Ideal.Quotient.mk _ (integralDiscPolynomial v p) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, gauss_mem_parameter_power v π nz small n]
  change ‖polynomialUnitGaussEmbedding v (p.map v.valuationSubring.subtype)‖ ≤ _ ↔ _
  rw [polynomialUnitGaussEmbedding_norm]
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton, (Valuation.valuationSubring.integers v).dvd_iff_le]
  let P := p.map v.valuationSubring.subtype
  constructor
  · intro h j
    have h' := (P.le_gaussNorm (valuationRealAbsoluteValue v) (by norm_num : (0:ℝ) ≤ 1) j).trans h
    simp only [one_pow, mul_one, P, coeff_map] at h'
    change v ((p.coeff j : v.valuationSubring) : L) ≤ v (π^n)
    rw [map_pow]
    exact_mod_cast h'
  · intro h
    obtain ⟨j,hj⟩ := P.exists_eq_gaussNorm (valuationRealAbsoluteValue v) 1
    rw [hj, one_pow, mul_one]
    have bound := h j
    change v ((p.coeff j : v.valuationSubring) : L) ≤ v (π^n) at bound
    rw [map_pow] at bound
    change (v (P.coeff j) : ℝ) ≤ _
    simp only [P, coeff_map]
    change (v (p.coeff j : L) : ℝ) ≤ (v π : ℝ)^n
    exact_mod_cast bound

/-- The quotient isomorphism is induced by the coefficient and coordinate
map from polynomials over the valuation ring. -/
def gauss_disc_thickening (π : L) (nz : π ≠ 0) (small : v π < 1) (n : ℕ) :
    (v.valuationSubring ⧸ (Ideal.span {(⟨π,small.le⟩ : v.valuationSubring)})^n)[X] ≃+*
      integralGauss v ⧸ (Ideal.span {gaussUniformizer v π small})^n :=
  (Ideal.polynomialQuotientEquivQuotientPolynomial _).trans
    ((Ideal.quotEquivOfEq (gaussPolynomialReduction_kernel v π nz small n).symm).trans
      ((gaussPolynomialReduction v π small n).quotientKerEquivOfSurjective
        (gaussPolynomialReduction_surjective v π nz small n)))

end Katz.GaussChartSpecialization
