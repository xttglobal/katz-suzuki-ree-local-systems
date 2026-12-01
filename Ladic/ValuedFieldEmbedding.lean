/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteValuedSubfield
public import Mathlib.Topology.Algebra.Algebra

@[expose] public section

namespace Ladic

open Filter
open scoped Topology Uniformity

section Basis
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [Valued K Γ]

/-- The uniformity version of the cofinal valuation-power basis. -/
theorem valuation_uniform_power_basis {π : K} (hπ₀ : π ≠ 0)
    (hπ : (Valued.v : Valuation K Γ) π < 1) :
    (𝓤 K).HasBasis (fun _ : ℕ => True)
      (fun n => {p : K × K | (Valued.v : Valuation K Γ) (p.2 - p.1) <
        Valued.v π ^ n}) := by
  rw [uniformity_eq_comap_nhds_zero]
  exact (valuation_power_basis (Γ := Γ) hπ₀ hπ).comap _

end Basis

variable {B K Γ Δ : Type*} [Field B] [Field K]
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
    [LinearOrderedCommGroupWithZero Δ] [MulArchimedean Δ]
    [Valued B Γ] [Valued K Δ]
    [(Valued.v : Valuation B Γ).IsNontrivial]

/-- A field embedding compatible with valuation order is a uniform embedding.
The valuations may use different value groups or normalizations. -/
theorem isUniformEmbedding_of_valuation_compat (f : B →+* K)
    (hf : (Valued.v : Valuation B Γ).IsEquiv
      ((Valued.v : Valuation K Δ).comap f)) : IsUniformEmbedding f := by
  let v : Valuation B Γ := Valued.v
  let w : Valuation K Δ := Valued.v
  have hcmp (a b : B) : v a < v b ↔ w (f a) < w (f b) :=
    Valuation.isEquiv_iff_val_lt_val.mp hf
  obtain ⟨π, hπ₀, hπ⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  have hπK₀ : f π ≠ 0 := (map_ne_zero f).mpr hπ₀
  have hπK : w (f π) < 1 := by
    simpa only [map_one] using (hcmp π 1).mp (by simpa only [map_one] using hπ)
  rw [(valuation_uniform_power_basis (Γ := Γ) hπ₀ hπ).isUniformEmbedding_iff'
    (valuation_uniform_power_basis (Γ := Δ) hπK₀ hπK)]
  refine ⟨f.injective, ?_, ?_⟩
  · intro n _
    refine ⟨n, trivial, fun a b hab => ?_⟩
    change w (f b - f a) < w (f π) ^ n
    rw [← map_sub, ← map_pow, ← map_pow]
    apply (hcmp (b - a) (π ^ n)).mp
    change v (b - a) < v π ^ n at hab
    simpa only [map_pow] using hab
  · intro n _
    refine ⟨n, trivial, fun a b hab => ?_⟩
    change v (b - a) < v π ^ n
    rw [← map_pow]
    apply (hcmp (b - a) (π ^ n)).mpr
    change w (f b - f a) < w (f π) ^ n at hab
    simpa only [map_sub, map_pow] using hab

/-- Scalar continuity follows from compatibility of the base valuation. -/
theorem continuousSMul_of_valuation_compat [Algebra B K]
    (hf : (Valued.v : Valuation B Γ).IsEquiv
      ((Valued.v : Valuation K Δ).comap (algebraMap B K))) : ContinuousSMul B K :=
  continuousSMul_of_algebraMap B K
    (isUniformEmbedding_of_valuation_compat (algebraMap B K) hf).uniformContinuous.continuous

end Ladic
