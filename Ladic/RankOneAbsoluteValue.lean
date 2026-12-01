/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! Rank-one valuation norms supply the real absolute values required by
Mathlib's finite weak-approximation theorem. Distinct conjugate valuation
rings give inequivalent absolute values. -/

@[expose] public noncomputable section
namespace Ladic
variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) [Valuation.RankOne v]

def rankOneAbsoluteValue : AbsoluteValue E ℝ where
  toFun := v.norm
  map_mul' x y := by simp only [Valuation.norm, ← NNReal.coe_mul, map_mul]
  nonneg' := v.norm_nonneg
  eq_zero' x := ⟨v.norm_eq_zero, fun hx => by simp only [hx, Valuation.norm, map_zero, NNReal.coe_zero]⟩
  add_le' x y := (v.norm_add_le x y).trans
    (max_le_add_of_nonneg (v.norm_nonneg x) (v.norm_nonneg y))

theorem rankOneAbsoluteValue_le (x y : E) :
    rankOneAbsoluteValue v x ≤ rankOneAbsoluteValue v y ↔ v x ≤ v y := by
  rw [← v.restrict_le_iff, ← (Valuation.RankOne.strictMono v).le_iff_le]
  rfl

theorem rankOneAbsoluteValue_nontrivial : (rankOneAbsoluteValue v).IsNontrivial := by
  obtain ⟨x, hx0, hx1⟩ := Valuation.RankOne.nontrivial v
  refine ⟨x, fun he => hx0 (by rw [he, map_zero]), fun he => hx1 ?_⟩
  apply le_antisymm
  · have h := (rankOneAbsoluteValue_le v x 1).mp
      (by simpa only [map_one] using le_of_eq he)
    simpa only [map_one] using h
  · have h := (rankOneAbsoluteValue_le v 1 x).mp
      (by simpa only [map_one] using le_of_eq he.symm)
    simpa only [map_one] using h

def conjugateRankOneAbsoluteValue (σ : E ≃+* E) : AbsoluteValue E ℝ where
  toFun x := rankOneAbsoluteValue v (σ x)
  map_mul' x y := by rw [map_mul, map_mul]
  nonneg' x := AbsoluteValue.nonneg _ _
  eq_zero' x := by rw [AbsoluteValue.eq_zero]; exact σ.map_eq_zero_iff
  add_le' x y := by rw [map_add]; exact AbsoluteValue.add_le _ _ _

theorem conjugateRankOneAbsoluteValue_inequivalent (σ τ : E ≃+* E)
    (h : v.valuationSubring.comap σ.toRingHom ≠ v.valuationSubring.comap τ.toRingHom) :
    ¬ (conjugateRankOneAbsoluteValue v σ).IsEquiv
      (conjugateRankOneAbsoluteValue v τ) := by
  intro he
  apply h
  ext x
  change v (σ x) ≤ 1 ↔ v (τ x) ≤ 1
  have hc := he.le_one_iff (x := x)
  have hs : rankOneAbsoluteValue v (σ x) ≤ 1 ↔ v (σ x) ≤ 1 := by
    simpa only [map_one] using rankOneAbsoluteValue_le v (σ x) 1
  have ht : rankOneAbsoluteValue v (τ x) ≤ 1 ↔ v (τ x) ≤ 1 := by
    simpa only [map_one] using rankOneAbsoluteValue_le v (τ x) 1
  exact hs.symm.trans (hc.trans ht)

theorem conjugateRankOneAbsoluteValue_weakApproximation
    {ι : Type*} [Finite ι] (σ : ι → E ≃+* E)
    (h : Pairwise fun i j =>
      v.valuationSubring.comap (σ i).toRingHom ≠ v.valuationSubring.comap (σ j).toRingHom) :
    DenseRange (algebraMap E ((i : ι) → WithAbs (conjugateRankOneAbsoluteValue v (σ i)))) := by
  apply AbsoluteValue.denseRange_algebraMap_pi
  · intro i
    obtain ⟨x, hx, hnx⟩ := rankOneAbsoluteValue_nontrivial v
    refine ⟨(σ i).symm x, fun he => hx ?_, ?_⟩
    · have := congrArg (σ i) he
      simpa only [RingEquiv.apply_symm_apply, map_zero] using this
    · change rankOneAbsoluteValue v ((σ i) ((σ i).symm x)) ≠ 1
      simpa only [RingEquiv.apply_symm_apply] using hnx
  · intro i j hij
    exact conjugateRankOneAbsoluteValue_inequivalent v (σ i) (σ j) (h hij)

end Ladic
