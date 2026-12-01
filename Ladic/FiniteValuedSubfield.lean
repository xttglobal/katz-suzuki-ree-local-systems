/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompleteValuationHenselian
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.IntermediateField

@[expose] public section

namespace Ladic

open Filter Set MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
open scoped Topology WithZero

section General
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [Valued K Γ]

/-- Powers of any nonzero element of positive valuation define the topology. -/
theorem valuation_power_basis {π : K} (hπ₀ : π ≠ 0)
    (hπ : (Valued.v : Valuation K Γ) π < 1) :
    (𝓝 (0 : K)).HasBasis (fun _ : ℕ => True)
      (fun n => {x : K | (Valued.v : Valuation K Γ) x < Valued.v π ^ n}) := by
  let v : Valuation K Γ := Valued.v
  apply (Valued.hasBasis_nhds_zero K Γ).to_hasBasis
  · intro γ _
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hπ
      (Units.map (embedding (f := (.ofClass v))) γ)
    refine ⟨n, trivial, fun x hx => ?_⟩
    rw [Set.mem_setOf_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact hx.trans hn
  · intro n _
    refine ⟨Units.mk0 (v.restrict (π ^ n))
      (v.restrict.ne_zero_iff.mpr (pow_ne_zero n hπ₀)), trivial, ?_⟩
    intro x hx
    change v.restrict x < v.restrict (π ^ n) at hx
    rw [v.restrict_lt_iff, map_pow] at hx
    exact hx

/-- Restriction to a nontrivially valued subfield preserves its inherited
uniform structure. No completeness of the subfield is assumed. -/
@[implicit_reducible] noncomputable def valuedSubfield (L : Subfield K)
    [(Valued.v.comap L.subtype : Valuation L Γ).IsNontrivial] : Valued L Γ := by
  let v : Valuation K Γ := Valued.v
  let w := v.comap L.subtype
  let π := Classical.choose (Valuation.IsNontrivial.exists_lt_one (v := w))
  have hπ₀ : π ≠ 0 := (Classical.choose_spec
    (Valuation.IsNontrivial.exists_lt_one (v := w))).1
  have hπ : w π < 1 := (Classical.choose_spec
    (Valuation.IsNontrivial.exists_lt_one (v := w))).2
  have hπK : (π : K) ≠ 0 := fun h => hπ₀ (Subtype.ext h)
  exact {
    toUniformSpace := inferInstance
    toIsUniformAddGroup := L.toSubring.toAddSubgroup.isUniformAddGroup
    v := w
    is_topological_valuation := fun s => by
      rw [nhds_subtype]
      change s ∈ Filter.comap (fun a : L => (a : K)) (𝓝 (0 : K)) ↔ _
      rw [((valuation_power_basis (Γ := Γ) hπK hπ).comap
        (fun a : L => (a : K))).mem_iff]
      constructor
      · rintro ⟨n, _, hn⟩
        refine ⟨Units.mk0 (w.restrict (π ^ n))
          (w.restrict.ne_zero_iff.mpr (pow_ne_zero n hπ₀)), ?_⟩
        intro x hx
        apply hn
        change w.restrict x < w.restrict (π ^ n) at hx
        rw [w.restrict_lt_iff, map_pow] at hx
        exact hx
      · rintro ⟨γ, hγ⟩
        obtain ⟨n, hn⟩ := exists_pow_lt₀ hπ
          (Units.map (embedding (f := (.ofClass w))) γ)
        refine ⟨n, trivial, fun x hx => hγ ?_⟩
        rw [Set.mem_setOf_eq, Valuation.restrict_lt_iff_lt_embedding]
        exact hx.trans hn }

end General

variable {K : Type*} [Field K] [Valued K ℤᵐ⁰]

/-- A finite intermediate field over a complete base has a Henselian
restricted integer-valued valuation. Scalar continuity refers to the ambient
valuation topology, and the restricted valuation must be nontrivial. -/
theorem henselian_finite_intermediateField
    (B : Type*) [NontriviallyNormedField B] [CompleteSpace B]
    [Algebra B K] [ContinuousSMul B K] (L : IntermediateField B K)
    [FiniteDimensional B L]
    [(Valued.v.comap L.toSubfield.subtype : Valuation L ℤᵐ⁰).IsNontrivial] :
    HenselianLocalRing
      (Valued.v.comap L.toSubfield.subtype : Valuation L ℤᵐ⁰).valuationSubring := by
  letI : Valued L ℤᵐ⁰ := valuedSubfield L.toSubfield
  letI : IsUniformAddGroup L := L.toSubfield.toSubring.toAddSubgroup.isUniformAddGroup
  letI : CompleteSpace L := FiniteDimensional.complete B L
  exact henselian_integerValued_of_complete L

end Ladic
