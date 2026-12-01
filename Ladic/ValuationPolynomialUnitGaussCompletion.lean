/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Analysis.Normed.Ring.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.CharP.Algebra

/-! The norm completion of valued polynomials at unit Gauss radius. Its
polynomial embedding retains the original coefficients and norm. Strict
coefficient smallness implies strict completion norm smallness, without
replacing the topology by the formal degree topology. -/
noncomputable section
namespace Ladic
open Polynomial UniformSpace
set_option autoImplicit false
variable {K : Type} [Field K] (v : Valuation K NNReal)

def valuationRealAbsoluteValue : AbsoluteValue K ℝ where
  toFun x := (v x : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by rw [NNReal.coe_eq_zero]; exact Valuation.zero_iff v
  add_le' x y := by
    have h : (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y : ℝ) := by exact_mod_cast v.map_add x y
    exact h.trans (max_le (le_add_of_nonneg_right (NNReal.coe_nonneg _))
      (le_add_of_nonneg_left (NNReal.coe_nonneg _)))

theorem valuationRealAbsoluteValue_nonarchimedean :
    IsNonarchimedean (valuationRealAbsoluteValue v) := by
  intro x y
  change (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y : ℝ)
  exact_mod_cast v.map_add x y

def polynomialUnitGaussAbsoluteValue : AbsoluteValue K[X] ℝ := by
  letI : IsAbsoluteValue (Polynomial.gaussNorm (valuationRealAbsoluteValue v) 1) :=
    Polynomial.gaussNorm_isAbsoluteValue (valuationRealAbsoluteValue_nonarchimedean v)
      (by norm_num : (0 : ℝ) < 1)
  exact IsAbsoluteValue.toAbsoluteValue (Polynomial.gaussNorm (valuationRealAbsoluteValue v) 1)

abbrev unitGaussPolynomial := WithAbs (polynomialUnitGaussAbsoluteValue v)

instance unitGaussPolynomialNormedCommRing : NormedCommRing (unitGaussPolynomial v) where
  __ : NormedRing (unitGaussPolynomial v) := inferInstance
  __ : CommRing (unitGaussPolynomial v) := inferInstance

theorem unitGaussPolynomial_norm_nonarchimedean :
    IsNonarchimedean (norm : unitGaussPolynomial v → ℝ) := by
  intro x y
  change (x.ofAbs + y.ofAbs).gaussNorm (valuationRealAbsoluteValue v) 1 ≤
    max (x.ofAbs.gaussNorm (valuationRealAbsoluteValue v) 1)
      (y.ofAbs.gaussNorm (valuationRealAbsoluteValue v) 1)
  exact Polynomial.isNonarchimedean_gaussNorm (valuationRealAbsoluteValue v)
    (valuationRealAbsoluteValue_nonarchimedean v) (by norm_num) _ _

abbrev unitGaussCompletion := Completion (unitGaussPolynomial v)

def polynomialUnitGaussEmbedding : K[X] →+* unitGaussCompletion v :=
  Completion.coeRingHom.comp (WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).symm.toRingHom

theorem polynomialUnitGaussEmbedding_norm (f : K[X]) :
    ‖polynomialUnitGaussEmbedding v f‖ = f.gaussNorm (valuationRealAbsoluteValue v) 1 := by
  change ‖((WithAbs.toAbs (polynomialUnitGaussAbsoluteValue v) f) :
    Completion (unitGaussPolynomial v))‖ = _
  rw [Completion.norm_coe]
  rfl

theorem polynomialUnitGaussEmbedding_injective : Function.Injective (polynomialUnitGaussEmbedding v) :=
  (Completion.coe_injective _).comp (WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).symm.injective

instance unitGaussCompletionNontrivial : Nontrivial (unitGaussCompletion v) :=
  Function.Injective.nontrivial (polynomialUnitGaussEmbedding_injective v)

theorem polynomialUnitGaussEmbedding_strict (f : K[X])
    (hf : ∀ i : ℕ, v (f.coeff i) < 1) : ‖polynomialUnitGaussEmbedding v f‖ < 1 := by
  rw [polynomialUnitGaussEmbedding_norm]
  obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm (valuationRealAbsoluteValue v) 1
  rw [hi, one_pow, mul_one]
  change (v (f.coeff i) : ℝ) < 1
  exact_mod_cast hf i

theorem unitGaussCompletion_norm_nonarchimedean :
    IsNonarchimedean (norm : unitGaussCompletion v → ℝ) := by
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_le <;> fun_prop
  | ih x y =>
    simpa only [← Completion.coe_add, Completion.norm_coe] using
      unitGaussPolynomial_norm_nonarchimedean v x y

instance unitGaussPolynomialCharP [CharP K 3] : CharP (unitGaussPolynomial v) 3 :=
  charP_of_injective_ringHom (f := (WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).symm.toRingHom)
    (WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).symm.injective 3

instance unitGaussCompletionCharP [CharP K 3] : CharP (unitGaussCompletion v) 3 :=
  charP_of_injective_ringHom (f := Completion.coeRingHom) (Completion.coe_injective _) 3

end Ladic
