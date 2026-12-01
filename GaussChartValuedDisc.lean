/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import Ladic.UnitGaussIntegralPolynomialDensity
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.UniformRing

/-! The closed Gauss disc on points valued in arbitrary complete valued
fields. A largest coefficient controls evaluation even when the target
value group has higher rank. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic UniformSpace Filter Topology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {L E Δ : Type} [Field L] [Field E] [LinearOrderedCommGroupWithZero Δ]
  [Valued E Δ] (v : Valuation L NNReal) (u : L →+* E)
local notation "w" => (Valued.v : Valuation E Δ)
local notation "Lv" => WithAbs (valuationRealAbsoluteValue v)
local notation "Pv" => unitGaussPolynomial v
local notation "D" => unitGaussCompletion v

def valuedPolynomialEvaluation (z : E) : Pv →+* E :=
  (eval₂RingHom u z).comp (WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).toRingHom

theorem valuedPolynomialEvaluation_bound
    (order : ∀ a b, v a ≤ v b → w (u a) ≤ w (u b)) (z : E) (hz : w z ≤ 1) (p : L[X]) :
    ∃ i, (v (p.coeff i) : ℝ) = p.gaussNorm (valuationRealAbsoluteValue v) 1 ∧
      w (p.eval₂ u z) ≤ w (u (p.coeff i)) := by
  obtain ⟨i,hi⟩ := p.exists_eq_gaussNorm (valuationRealAbsoluteValue v) 1
  simp only [one_pow,mul_one] at hi
  change p.gaussNorm (valuationRealAbsoluteValue v) 1 = (v (p.coeff i) : ℝ) at hi
  refine ⟨i, hi.symm, ?_⟩
  rw [eval₂_eq_sum, Polynomial.sum_def]
  apply (w).map_sum_le
  intro j _
  rw [map_mul, map_pow]
  refine (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz)).trans (order _ _ ?_)
  have h := p.le_gaussNorm (valuationRealAbsoluteValue v) (by norm_num : (0:ℝ) ≤ 1) j
  simp only [one_pow,mul_one,hi] at h
  exact_mod_cast h

variable (order : ∀ a b : L, v a ≤ v b → (Valued.v : Valuation E Δ) (u a) ≤ (Valued.v : Valuation E Δ) (u b))
    (cont : Continuous (fun a : WithAbs (valuationRealAbsoluteValue v) => u a.ofAbs))

include order cont in
theorem valuedPolynomialEvaluation_continuous (z : E) (hz : w z ≤ 1) :
    Continuous (valuedPolynomialEvaluation v u z) := by
  apply continuous_of_continuousAt_zero (valuedPolynomialEvaluation v u z)
  rw [ContinuousAt, map_zero]
  apply (Valued.hasBasis_nhds_zero E Δ).tendsto_right_iff.mpr
  intro γ _
  let U := {y : E | (w).restrict y < γ.val}
  have hU : U ∈ 𝓝 (0:E) := Valued.mem_nhds_zero.mpr ⟨γ, Set.Subset.rfl⟩
  have maps : Tendsto (fun a : Lv => u a.ofAbs) (𝓝 0) (𝓝 (0:E)) := by
    have h := cont.continuousAt (x := (0:Lv))
    change Tendsto _ _ (𝓝 (u 0)) at h
    rwa [map_zero] at h
  obtain ⟨ε, εpos, tube⟩ := Metric.mem_nhds_iff.mp (maps hU)
  apply Filter.mem_of_superset (Metric.ball_mem_nhds (0:Pv) εpos)
  intro a ha
  let p := a.ofAbs
  obtain ⟨i,hi,bound⟩ := valuedPolynomialEvaluation_bound v u order z hz p
  have small : ‖a‖ < ε := by simpa [Metric.mem_ball,dist_zero_right] using ha
  change p.gaussNorm (valuationRealAbsoluteValue v) 1 < ε at small
  let b : Lv := WithAbs.toAbs _ (p.coeff i)
  have hb : b ∈ Metric.ball (0:Lv) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    change (v (p.coeff i) : ℝ) < ε
    exact hi.trans_lt small
  exact ((w).restrict_le_iff.mpr bound).trans_lt (tube hb)

variable [CompleteSpace E]

def valuedGaussDiscEvaluation (z : E) (hz : w z ≤ 1) : D →+* E :=
  Completion.extensionHom (valuedPolynomialEvaluation v u z)
    (valuedPolynomialEvaluation_continuous v u order cont z hz)

theorem valuedGaussDiscEvaluation_continuous (z : E) (hz : w z ≤ 1) :
    Continuous (valuedGaussDiscEvaluation v u order cont z hz) := Completion.continuous_extension

theorem valuedGaussDiscEvaluation_polynomial (z : E) (hz : w z ≤ 1) (p : L[X]) :
    valuedGaussDiscEvaluation v u order cont z hz (polynomialUnitGaussEmbedding v p) = p.eval₂ u z :=
  Completion.extensionHom_coe _ _ (WithAbs.toAbs _ p)

theorem valuedGaussDiscEvaluation_unique (z : E) (hz : w z ≤ 1) (f : D →+* E) (hf : Continuous f)
    (coeff : ∀ a, f (polynomialUnitGaussEmbedding v (C a)) = u a)
    (coord : f (polynomialUnitGaussEmbedding v X) = z) :
    f = valuedGaussDiscEvaluation v u order cont z hz := by
  have pol : f.comp (polynomialUnitGaussEmbedding v) = eval₂RingHom u z :=
    Polynomial.ringHom_ext (fun a => (coeff a).trans (eval₂_C ..).symm) (coord.trans (eval₂_X ..).symm)
  apply RingHom.ext
  intro a
  induction a using Completion.induction_on with
  | hp => exact isClosed_eq hf (valuedGaussDiscEvaluation_continuous v u order cont z hz)
  | ih a =>
    let p := a.ofAbs
    change f (polynomialUnitGaussEmbedding v p) = valuedGaussDiscEvaluation v u order cont z hz (polynomialUnitGaussEmbedding v p)
    rw [valuedGaussDiscEvaluation_polynomial]
    exact DFunLike.congr_fun pol p

/-- Evaluation at a bounded parameter carries the full integral Gauss
ring into the integers of the valued target, in every rank. -/
theorem valuedGaussDiscEvaluation_integral (z : E) (hz : w z ≤ 1) (a : D) (ha : ‖a‖ ≤ 1) :
    w (valuedGaussDiscEvaluation v u order cont z hz a) ≤ 1 := by
  let ev := valuedGaussDiscEvaluation v u order cont z hz
  let V := ev ⁻¹' ((w).valuationSubring : Set E)
  have closed : IsClosed V := (Valued.isClosed_valuationSubring E).preimage
    (valuedGaussDiscEvaluation_continuous v u order cont z hz)
  change a ∈ V
  rw [← closed.closure_eq, Metric.mem_closure_iff]
  intro ε pos
  obtain ⟨f, close⟩ := unitGaussIntegralPolynomial_approximation v a ha ε pos
  let p : L[X] := f.map v.valuationSubring.subtype
  refine ⟨polynomialUnitGaussEmbedding v p, ?_, ?_⟩
  · change w (valuedGaussDiscEvaluation v u order cont z hz (polynomialUnitGaussEmbedding v p)) ≤ 1
    rw [valuedGaussDiscEvaluation_polynomial]
    obtain ⟨i,_,bound⟩ := valuedPolynomialEvaluation_bound v u order z hz p
    have coeff : v (p.coeff i) ≤ v 1 := by
      rw [map_one]
      change v ((f.map v.valuationSubring.subtype).coeff i) ≤ 1
      rw [Polynomial.coeff_map]
      exact (f.coeff i).property
    exact bound.trans (by simpa using order _ _ coeff)
  · simpa only [dist_eq_norm] using close

private theorem parameter_norm_le_one : ‖polynomialUnitGaussEmbedding v (X : L[X])‖ ≤ 1 :=
  (polynomialUnitGaussEmbedding_norm_le_one_iff v X).mpr (by
    intro i
    by_cases h : 1 = i <;> simp [Polynomial.coeff_X, h])

/-- The coordinate recovers the parameter of a continuous map of
valued pairs. Thus the unit closed disc represents bounded points. -/
def valuedGaussDiscPoints :
    {f : D →+* E // Continuous f ∧
      (∀ a, f (polynomialUnitGaussEmbedding v (C a)) = u a) ∧
      ∀ a : D, ‖a‖ ≤ 1 → w (f a) ≤ 1} ≃ {z : E // w z ≤ 1} where
  toFun f := ⟨f.val (polynomialUnitGaussEmbedding v X), f.property.2.2 _
    (parameter_norm_le_one v)⟩
  invFun z := ⟨valuedGaussDiscEvaluation v u order cont z.val z.property,
    valuedGaussDiscEvaluation_continuous v u order cont z.val z.property,
    fun a => (valuedGaussDiscEvaluation_polynomial v u order cont z.val z.property (C a)).trans (eval₂_C ..),
    valuedGaussDiscEvaluation_integral v u order cont z.val z.property⟩
  left_inv f := by
    apply Subtype.ext
    apply Eq.symm
    apply valuedGaussDiscEvaluation_unique v u order cont _ _ f.val f.property.1 f.property.2.1 rfl
    exact f.property.2.2 _ (parameter_norm_le_one v)
  right_inv z := Subtype.ext ((valuedGaussDiscEvaluation_polynomial v u order cont z.val z.property X).trans (eval₂_X ..))

end Katz.GaussChartSpecialization
