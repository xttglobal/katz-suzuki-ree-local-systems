/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachPowerBounds
import GaussChartDenseRestriction
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.Finite

/-! The topology on the generic finite pullback is the finite-algebra
topology over the one-variable Tate algebra. Continuity of a map to a
Banach algebra over the ground field can be tested on its scalar map. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct Topology Katz.FormalSpecialization
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

theorem finiteAlgebra_uniformBound {R B E : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [NormedCommRing E] (f : B →+* E) (M : NNReal)
    (h : ∀ r : R, ‖f (algebraMap R B r)‖ ≤ M) : ∃ C : NNReal, ∀ b : B, ‖f b‖ ≤ C := by
  classical
  obtain ⟨n,l,hl⟩ := Module.Finite.exists_fin' R B
  let basis := Pi.basisFun R (Fin n)
  refine ⟨∑ i, M*‖f (l (basis i))‖₊,?_⟩
  intro b
  obtain ⟨a,rfl⟩ := hl b
  have expansion : f (l a) = ∑ i, f (algebraMap R B (basis.repr a i)) * f (l (basis i)) := by
    conv_lhs => rw [← basis.sum_repr a]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [l.map_smul,Algebra.smul_def,map_mul]
  rw [expansion,NNReal.coe_sum]
  apply norm_sum_le_of_le
  intro i _
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))

theorem continuous_to_Banach_of_bounded_lattice {B T E : Type} [CommRing B] [CommRing T]
    [NormedCommRing E] [Algebra B T] (p : B) [IsLocalization.Away p T]
    (f : T →+* E) (d C : NNReal) (small : d < 1)
    (param : ∀ n : ℕ, ‖f (algebraMap B T (p^n))‖ ≤ (d:ℝ)^n)
    (bounded : ∀ b : B, ‖f (algebraMap B T b)‖ ≤ C) :
    @Continuous _ _ (tateTopology p T) _ f := by
  letI := tateTopology p T
  letI := (tateBasis p T).toRingFilterBasis.isTopologicalRing
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt,map_zero]
  apply ((tateBasis p T).hasBasis_nhds_zero.tendsto_iff (Metric.nhds_basis_ball)).mpr
  intro ε pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / ((C:ℝ)+1) by positivity)
      (show (d:ℝ) < 1 by exact_mod_cast small)
  refine ⟨n,trivial,?_⟩
  intro x hx
  obtain ⟨b,rfl⟩ := (mem_tateLattice p T n _).mp hx
  rw [Metric.mem_ball,dist_zero_right,map_mul,map_mul]
  have strict := (lt_div_iff₀ (show 0 < (C:ℝ)+1 by positivity)).mp hn
  exact (norm_mul_le _ _).trans_lt ((mul_le_mul (param n) ((bounded b).trans (by simp))
    (norm_nonneg _) (by positivity)).trans_lt strict)

variable {L k A D E : Type} [Field L] [Field k] [NormedCommRing E]
    [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D] [Module.Finite k[X] D]
    {v : Valuation L NNReal} {c : k →+* L} {unit : ∀ s : k, s ≠ 0 → v (c s) = 1}
    {a : L} {r : Lˣ} (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1) (u : L →+* E) (hu : ∀ s : L, ‖u s‖ = (v s : ℝ))
local notation "S" => unitGaussCompletion v
local notation "O" => integralGauss v
local notation "B" => boundedConstantPullback v c unit D
local notation "T" => finitePullback v a r A
local notation "par" => chartUniformizer v c unit D π small
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "coeff" => (polynomialUnitGaussEmbedding v).comp (C : L →+* L[X])

include hu in
theorem chartRingHom_continuous (f : T →+* E) (g : S →+* E)
    (scalar : f.comp (algebraMap S T) = g) (cont : Continuous g) (over : g.comp coeff = u) :
    letI := (chart).generic.toAlgebra
    letI := canonicalChart_generic_localization red model π nz small
    @Continuous _ _ (tateTopology par T) _ f := by
  letI : Algebra k[X] O := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] S := ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  obtain ⟨M,hM⟩ := uniformBound_of_continuous_over_field v coeff (unitGauss_scalar_isometry v) u g over cont π nz small (fun y : O => y.val) 1 (fun y => y.property)
  let F := f.comp (chart).generic
  have coeffBound (x : O) : ‖F (algebraMap O B x)‖ ≤ M := by
    have ring : (chart).generic (algebraMap O B x) = algebraMap S T x.val := by
      change model.symm (Algebra.TensorProduct.map _ _ (x ⊗ₜ[k[X]] (1:D))) = _
      rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
      exact model.symm.commutes _
    change ‖f ((chart).generic _)‖ ≤ M
    rw [ring,show f (algebraMap S T x.val) = g x.val from RingHom.congr_fun scalar x.val]
    exact hM x
  obtain ⟨C,hC⟩ := finiteAlgebra_uniformBound (R := O) F M coeffBound
  apply continuous_to_Banach_of_bounded_lattice par f (v π) C small _ hC
  intro n
  change ‖f ((chart).generic (par^n))‖ ≤ _
  rw [map_pow,chart_generic_parameter,← map_pow,← map_pow]
  change ‖f (algebraMap S T (coeff (π^n)))‖ ≤ _
  rw [show f (algebraMap S T (coeff (π^n))) = g (coeff (π^n)) from RingHom.congr_fun scalar _,
    show g (coeff (π^n)) = u (π^n) from RingHom.congr_fun over _,hu,map_pow,NNReal.coe_pow]

end Katz.GaussChartSpecialization
