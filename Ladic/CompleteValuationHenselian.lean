/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import Mathlib.GroupTheory.ArchimedeanDensely

@[expose] public section

/-! A complete rank-one discretely valued field has a Henselian valuation
ring. The induced topology is proved maximal-ideal-adic using a uniformizer. -/

namespace Ladic

open IsLocalRing Filter Set MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
open scoped Topology WithZero

section General
variable (K Γ : Type*) [Field K] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [Valued K Γ]

variable [IsDiscreteValuationRing (Valued.v : Valuation K Γ).valuationSubring]

theorem valuationSubring_isAdic :
    IsAdic (maximalIdeal (Valued.v : Valuation K Γ).valuationSubring) := by
  let v : Valuation K Γ := Valued.v
  let O := v.valuationSubring
  letI : IsTopologicalRing O := inferInstanceAs (IsTopologicalRing O.toSubring)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hπ₀ : (π : K) ≠ 0 := by
    intro h
    exact hπ.ne_zero (Subtype.ext h)
  have hπv : v (π : K) < 1 :=
    (v.mem_maximalIdeal_iff).mp (by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      exact hπ.not_isUnit)
  have hmem (n : ℕ) (a : O) : a ∈ maximalIdeal O ^ n ↔ v (a : K) ≤ v (π : K) ^ n := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      (Valuation.valuationSubring.integers v).dvd_iff_le]
    change v (a : K) ≤ v ((π : K)^n) ↔ _
    rw [map_pow]
  apply isAdic_iff.mpr
  constructor
  · intro n
    have heq : ((maximalIdeal O ^ n : Ideal O) : Set O) =
        (fun a : O => (a : K)) ⁻¹' {a : K | (v).restrict a ≤ (v).restrict ((π : K)^n)} := by
      ext a
      rw [Set.mem_preimage, Set.mem_setOf_eq, (v).restrict_le_iff, map_pow]
      exact hmem n a
    rw [heq]
    exact (Valued.isOpen_closedBall K
      ((v).restrict.ne_zero_iff.mpr (pow_ne_zero n hπ₀))).preimage continuous_subtype_val
  · intro s hs
    rw [nhds_subtype] at hs
    obtain ⟨γ, _, hγ⟩ := ((Valued.hasBasis_nhds_zero K Γ).comap
      (fun a : O => (a : K))).mem_iff.mp hs
    let γ' : Γˣ := Units.map (embedding (f := (.ofClass v))) γ
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hπv γ'
    refine ⟨n, fun a ha => hγ ?_⟩
    change (v).restrict (a : K) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact ((hmem n a).mp ha).trans_lt hn

/-- Henselianity follows from completeness, not from an assumed local-ring
lifting property. Discreteness supplies the uniformizer and adic topology. -/
theorem henselian_valuationSubring_of_complete [CompleteSpace K] :
    HenselianLocalRing (Valued.v : Valuation K Γ).valuationSubring := by
  let v : Valuation K Γ := Valued.v
  let O := v.valuationSubring
  letI : IsUniformAddGroup O := O.toSubring.toAddSubgroup.isUniformAddGroup
  letI : CompleteSpace O := (Valued.isClosed_valuationSubring K).isComplete.completeSpace_coe
  letI : IsAdicComplete (maximalIdeal O) O :=
    (valuationSubring_isAdic K Γ).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
  exact { is_henselian := fun f hf a ha hd =>
    HenselianRing.is_henselian f hf a ha (hd.map (Ideal.Quotient.mk _)) }

end General

/-- In the integer-valued case, nontriviality supplies discreteness. -/
theorem henselian_integerValued_of_complete (K : Type*) [Field K]
    [Valued K ℤᵐ⁰] [CompleteSpace K] [(Valued.v : Valuation K ℤᵐ⁰).IsNontrivial] :
    HenselianLocalRing (Valued.v : Valuation K ℤᵐ⁰).valuationSubring :=
  henselian_valuationSubring_of_complete K ℤᵐ⁰

end Ladic
