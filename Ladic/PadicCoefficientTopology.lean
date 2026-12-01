/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.ZMod

@[expose] public section
open Filter Topology
namespace Ladic
variable (p : ℕ) [Fact p.Prime]

/-- Reduction of p-adic integers to the discrete finite quotient is continuous. -/
theorem continuous_padicReduction (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, nhds_discrete (ZMod (p ^ n)), tendsto_pure]
  have hr : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply sub_eq_zero.mp
  rw [← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)

/-- The finite reductions detect the p-adic topology, with no compactness assumption
on the source. This is the topological step needed to lift continuous sections. -/
theorem continuous_padic_iff_reductions {U : Type*} [TopologicalSpace U] (f : U → ℤ_[p]) :
    Continuous f ↔ ∀ n, Continuous (fun x => PadicInt.toZModPow n (f x)) := by
  refine ⟨fun hf n => (continuous_padicReduction p n).comp hf, fun hf => ?_⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  have he : ∀ᶠ y in 𝓝 x, PadicInt.toZModPow n (f y) = PadicInt.toZModPow n (f x) := by
    have ht := (hf n).continuousAt (x := x)
    rwa [ContinuousAt, nhds_discrete (ZMod (p ^ n)), tendsto_pure] at ht
  filter_upwards [he] with y hy
  apply lt_of_le_of_lt _ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hy, sub_self]

end Ladic
