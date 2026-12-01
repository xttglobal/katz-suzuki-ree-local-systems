/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachDomain
import «Adic spaces».HuberRings

/-! Automatic continuity of ring maps from the finite chart over the
disc algebra, for any nonarchimedean topological target. The finite set
of module generators turns a prescribed open additive subgroup in the
target into a single neighborhood condition on scalar coefficients. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct Topology Filter Katz.FormalSpecialization
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {L k A D E : Type} [Field L] [Field k] [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    [NonarchimedeanAddGroup E] [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Finite k[X] D] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ s : k, s ≠ 0 → v (c s) = 1} {a : L} {r : Lˣ}
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "S" => unitGaussCompletion v
local notation "O" => integralGauss v
local notation "B" => boundedConstantPullback v c unit D
local notation "T" => finitePullback v a r A
local notation "par" => chartUniformizer v c unit D π small
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "coeff" => (polynomialUnitGaussEmbedding v).comp (C : L →+* L[X])

theorem chart_continuous_over_disc (f : T →+* E) (g : S →+* E) (scalar : f.comp (algebraMap S T) = g)
    (cont : Continuous g) : chartRingHomContinuous red model π nz small f := by
  classical
  letI : Algebra k[X] O := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] S := ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  letI := tateTopology par T
  letI := (tateBasis par T).toRingFilterBasis.isTopologicalRing
  let F := f.comp (chart).generic
  have coeff_image (x : O) : F (algebraMap O B x) = g x.val := by
    have ring : (chart).generic (algebraMap O B x) = algebraMap S T x.val := by
      change model.symm (Algebra.TensorProduct.map _ _ (x ⊗ₜ[k[X]] (1:D))) = _
      rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
      exact model.symm.commutes _
    change f ((chart).generic _) = g _
    exact (congrArg f ring).trans (RingHom.congr_fun scalar _)
  have param : F par = g (coeff π) := (congrArg f (chart_generic_parameter red model π small)).trans
    (RingHom.congr_fun scalar _)
  obtain ⟨N,l,hl⟩ := Module.Finite.exists_fin' O B
  let b := Pi.basisFun O (Fin N)
  have expand (x : Fin N → O) : F (l x) = ∑ i, g ((b.repr x i : O) : S) * F (l (b i)) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [l.map_smul,Algebra.smul_def,map_mul,coeff_image]
  change Continuous f
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt,map_zero]
  intro U hU
  obtain ⟨G,hG⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
  let V := ⋂ i : Fin N, {s : S | g s * F (l (b i)) ∈ G}
  have opens : IsOpen V := isOpen_iInter_of_finite fun i => G.isOpen.preimage (cont.mul continuous_const)
  have zero : 0 ∈ V := Set.mem_iInter.mpr (fun i => by simp)
  obtain ⟨ε,pos,inside⟩ := Metric.mem_nhds_iff.mp (opens.mem_nhds zero)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one pos (show (v π:ℝ) < 1 by exact_mod_cast small)
  apply (tateBasis par T).hasBasis_nhds_zero.mem_iff.mpr
  refine ⟨n,trivial,?_⟩
  intro x hx
  obtain ⟨d,rfl⟩ := (mem_tateLattice par T n _).mp hx
  obtain ⟨a,rfl⟩ := hl d
  change F (par^n*l a) ∈ U
  apply hG
  rw [map_mul,map_pow,param,expand,Finset.mul_sum]
  apply G.sum_mem
  intro i _
  let o : O := b.repr a i
  have small_prod : coeff (π^n)*o.val ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    calc
      ‖coeff (π^n)*o.val‖ ≤ ‖coeff (π^n)‖ * ‖o.val‖ := norm_mul_le _ _
      _ ≤ ‖coeff (π^n)‖ := mul_le_of_le_one_right (norm_nonneg _) o.property
      _ < ε := by rw [unitGauss_scalar_isometry,map_pow,NNReal.coe_pow]; exact hn
  have belongs := Set.mem_iInter.mp (inside small_prod) i
  change g (coeff (π^n)*o.val) * F (l (b i)) ∈ G at belongs
  change g (coeff π)^n * (g o.val * F (l (b i))) ∈ G
  simpa only [map_mul,map_pow,mul_assoc] using belongs

end Katz.GaussChartSpecialization
