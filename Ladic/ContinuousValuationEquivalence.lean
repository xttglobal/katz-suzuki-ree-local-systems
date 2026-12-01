/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Topology.Algebra.Valued.WithZeroMulInt

@[expose] public section

namespace Ladic

open Filter
open scoped Topology

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [MulArchimedean Γ] [Valued K Γ]

omit [MulArchimedean Γ] in
private theorem value_lt_one_of_powers_tendsto {x : K}
    (hx : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0)) : Valued.v x < 1 := by
  have hh := (Valued.hasBasis_nhds_zero K Γ).tendsto_right_iff.mp hx 1 trivial
  have hv : ∀ᶠ n : ℕ in atTop,
      (Valued.v : Valuation K Γ).restrict (x ^ n) < Valued.v.restrict (1 : K) := by
    simpa only [Set.mem_setOf_eq, Units.val_one, map_one] using hh
  obtain ⟨n, hn⟩ := hv.exists
  rw [Valuation.restrict_lt_iff, map_pow, map_one] at hn
  by_contra! h
  exact not_lt_of_ge (one_le_pow₀ h) hn

/-- A continuous ring homomorphism preserves elements of positive valuation
in the rank-one topology; this follows by mapping their powers tending to zero. -/
theorem continuous_ringHom_value_lt_one (f : K →+* K) (hf : Continuous f)
    {x : K} (hx : (Valued.v : Valuation K Γ) x < 1) : Valued.v (f x) < 1 := by
  apply value_lt_one_of_powers_tendsto
  have ht := (hf.tendsto 0).comp (Valued.tendsto_zero_pow_of_v_lt_one hx)
  simpa only [Function.comp_def, map_pow, map_zero] using ht

/-- A continuous field automorphism with continuous inverse preserves
the valuation ordering, without an assumed isometry. -/
theorem continuous_ringEquiv_valuation_isEquiv (f : K ≃+* K)
    (hf : Continuous f) (hi : Continuous f.symm) :
    (Valued.v : Valuation K Γ).IsEquiv (Valued.v.comap f.toRingHom) := by
  rw [Valuation.isEquiv_iff_val_lt_one]
  intro x
  change Valued.v x < 1 ↔ Valued.v (f x) < 1
  constructor
  · exact continuous_ringHom_value_lt_one f.toRingHom hf
  · intro hx
    have hh := continuous_ringHom_value_lt_one f.symm.toRingHom hi hx
    change (Valued.v : Valuation K Γ) (f.symm (f x)) < 1 at hh
    simpa only [RingEquiv.symm_apply_apply] using hh

end Ladic
