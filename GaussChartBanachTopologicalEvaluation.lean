/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachDomain
import GaussChartBanachIntegral

/-! Continuous evaluation on arbitrary complete nonarchimedean test rings.
An open additive subgroup absorbs the whole polynomial sum whenever
power-boundedness makes the image of every coefficient times its
corresponding power sufficiently small. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial UniformSpace Filter Topology
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {L E : Type} [Field L] [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [NonarchimedeanAddGroup E] (v : Valuation L NNReal)
    (u : L →+* E) (cont : Continuous (fun b : WithAbs (valuationRealAbsoluteValue v) => u b.ofAbs))
local notation "S" => unitGaussCompletion v
local notation "P" => unitGaussPolynomial v
local notation "K" => WithAbs (valuationRealAbsoluteValue v)

def continuousDiscPolynomial (z : E) : P →+* E :=
  (eval₂RingHom u z).comp (WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).toRingHom

include cont in
theorem continuousDiscPolynomial_cont (z : E) (bounded : TopologicalRing.IsPowerBounded z) :
    Continuous (continuousDiscPolynomial v u z) := by
  have coeff : Tendsto (fun b : K => u b.ofAbs) (𝓝 0) (𝓝 0) := by
    have h := cont.continuousAt (x := (0:K))
    change Tendsto _ _ (𝓝 (u 0)) at h
    rwa [map_zero] at h
  apply continuous_of_continuousAt_zero (continuousDiscPolynomial v u z)
  rw [ContinuousAt,map_zero]
  intro U hU
  obtain ⟨G,hG⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
  obtain ⟨V,hV,absorbs⟩ := bounded (G:Set E) (G.isOpen.mem_nhds G.zero_mem)
  obtain ⟨ε,pos,tube⟩ := Metric.mem_nhds_iff.mp (coeff hV)
  apply Filter.mem_of_superset (Metric.ball_mem_nhds (0:P) pos)
  intro p hp
  apply hG
  change p.ofAbs.eval₂ u z ∈ G
  rw [eval₂_eq_sum,Polynomial.sum_def]
  apply G.sum_mem
  intro i _
  have tiny : p.ofAbs.gaussNorm (valuationRealAbsoluteValue v) 1 < ε := by
    change ‖p‖ < ε
    simpa only [Metric.mem_ball,dist_zero_right] using hp
  let b : K := WithAbs.toAbs _ (p.ofAbs.coeff i)
  have hb : b ∈ Metric.ball (0:K) ε := by
    rw [Metric.mem_ball,dist_zero_right]
    change valuationRealAbsoluteValue v (p.ofAbs.coeff i) < ε
    have h := p.ofAbs.le_gaussNorm (valuationRealAbsoluteValue v) (by norm_num : 0 ≤ (1:ℝ)) i
    simpa only [one_pow,mul_one] using h.trans_lt tiny
  rw [mul_comm]
  exact absorbs ⟨_,⟨i,rfl⟩,_,tube hb,rfl⟩

variable [CompleteSpace E] [T0Space E]
def topologicalDiscEvaluation (z : E) (bounded : TopologicalRing.IsPowerBounded z) : S →+* E :=
  Completion.extensionHom (continuousDiscPolynomial v u z) (continuousDiscPolynomial_cont v u cont z bounded)

theorem topologicalDiscEvaluation_cont (z : E) (h : TopologicalRing.IsPowerBounded z) :
    Continuous (topologicalDiscEvaluation v u cont z h) := Completion.continuous_extension

theorem topologicalDiscEvaluation_polynomial (z : E) (h : TopologicalRing.IsPowerBounded z) (p : L[X]) :
    topologicalDiscEvaluation v u cont z h (polynomialUnitGaussEmbedding v p) = p.eval₂ u z :=
  Completion.extensionHom_coe _ _ (WithAbs.toAbs _ p)

theorem topologicalDiscEvaluation_coordinate (a : L) (r : Lˣ) (z : E) (h : TopologicalRing.IsPowerBounded z) :
    topologicalDiscEvaluation v u cont z h (coordinate v a r X) = u a + u (r : L) * z := by
  change topologicalDiscEvaluation v u cont z h (polynomialUnitGaussEmbedding v (aeval _ X)) = _
  rw [aeval_X,topologicalDiscEvaluation_polynomial]
  simp

end Katz.GaussChartSpecialization
