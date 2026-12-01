/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartTateScalars
import GaussChartAdicComplete
import Ladic.UnitGaussIntegralPolynomialDensity

/-! The coordinate ring of the original curve maps densely to every
finite Gauss chart with its Tate ring topology. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic Algebra.TensorProduct Topology Filter
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 155000
set_option maxHeartbeats 1250000

private theorem tensor_dense {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [TopologicalSpace S]
    [TopologicalSpace (S ⊗[R] A)] [IsTopologicalRing (S ⊗[R] A)]
    (dense : DenseRange (algebraMap R S)) (cont : Continuous (algebraMap S (S ⊗[R] A))) :
    DenseRange (includeRight : A →ₐ[R] S ⊗[R] A) := by
  let f := (includeRight : A →ₐ[R] S ⊗[R] A).toRingHom
  let C := f.range.topologicalClosure
  have right (a : A) : f a ∈ C := f.range.le_topologicalClosure ⟨a,rfl⟩
  have left (s : S) : algebraMap S (S ⊗[R] A) s ∈ C := by
    have incl : Set.range (algebraMap R S) ⊆ (algebraMap S (S ⊗[R] A)) ⁻¹' (C : Set _) := by
      rintro _ ⟨r,rfl⟩
      change algebraMap S (S ⊗[R] A) (algebraMap R S r) ∈ C
      rw [← IsScalarTower.algebraMap_apply R S _ r, ← (includeRight : A →ₐ[R] S ⊗[R] A).commutes]
      exact right _
    exact (closure_minimal incl (f.range.isClosed_topologicalClosure.preimage cont)) (dense s)
  intro x
  change x ∈ C
  induction x using TensorProduct.induction_on with
  | zero => exact C.zero_mem
  | tmul s a =>
    have h := C.mul_mem (left s) (right a)
    change (s ⊗ₜ[R] 1) * (1 ⊗ₜ[R] a) ∈ C at h
    simpa only [tmul_mul_tmul,mul_one,one_mul] using h
  | add _ _ hx hy => exact C.add_mem hx hy

variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
  (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
  (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "O" => integralGauss v
local notation "S" => unitGaussCompletion v
local notation "B" => boundedConstantPullback v c unit D
local notation "T" => finitePullback v a r A
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "par" => chartUniformizer v c unit D π small

theorem coordinate_dense : DenseRange (coordinate v a r) := by
  apply Metric.denseRange_iff.mpr
  intro x ε pos
  obtain ⟨p,hp⟩ := polynomialUnitGaussEmbedding_approximation v x ε pos
  let coord : L[X] := C a + C (r : L)*X
  let inv : L[X] := C (↑r⁻¹ : L)*(X-C a)
  have cancel : inv.comp coord = X := by
    simp [inv,coord,sub_comp,add_comp,mul_comp,mul_add,← mul_assoc,← C_mul]
  refine ⟨p.comp inv,?_⟩
  have eq : (coordinate v a r) (p.comp inv) = polynomialUnitGaussEmbedding v p := by
    change polynomialUnitGaussEmbedding v ((p.comp inv).comp coord) = _
    rw [comp_assoc,cancel,comp_X]
  simpa only [eq,dist_eq_norm] using hp

theorem chart_scalar_continuous :
    letI := (chart).generic.toAlgebra
    letI := canonicalChart_generic_localization red model π nz small
    @Continuous S T _ (Katz.FormalSpecialization.tateTopology par T) (algebraMap S T) := by
  letI : Algebra k[X] O := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] S := ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  letI := Katz.FormalSpecialization.tateTopology par T
  letI := (Katz.FormalSpecialization.tateBasis par T).toRingFilterBasis.isTopologicalRing
  let inc := (includeLeft : O →ₐ[k[X]] O ⊗[k[X]] D)
  have over (b : O) : (chart).generic (inc b) = algebraMap S T b.val := by
    change model.symm (Algebra.TensorProduct.map _ _ (b ⊗ₜ[k[X]] (1:D))) = _
    rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
    exact model.symm.commutes _
  apply continuous_of_continuousAt_zero (algebraMap S T)
  rw [ContinuousAt,map_zero]
  have vp : 0 < (v π : ℝ) := by exact_mod_cast v.pos_iff.mpr nz
  have vz : (v π : ℝ) < 1 := by exact_mod_cast small
  apply ((Metric.nhds_basis_closedBall_pow (x := (0:S)) vp vz).tendsto_iff
    (Katz.FormalSpecialization.tateBasis par T).hasBasis_nhds_zero).mpr
  intro n _
  refine ⟨n,trivial,?_⟩
  intro x hx
  have le : ‖x‖ ≤ (v π : ℝ)^n := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  let b : O := ⟨x,le.trans (pow_le_one₀ vp.le vz.le)⟩
  have powmem := (gauss_mem_parameter_power v π nz small n b).mpr le
  obtain ⟨y,eq⟩ := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_pow (gaussUniformizer v π small) n) ▸ powmem)
  apply (Katz.FormalSpecialization.mem_tateLattice par T n _).mpr
  refine ⟨inc y,?_⟩
  change (chart).generic (par^n*inc y) = algebraMap S T x
  rw [← over b,eq]
  apply congrArg (chart).generic
  rw [map_mul,map_pow]
  rfl

theorem chart_restriction_dense :
    letI := (chart).generic.toAlgebra
    letI := canonicalChart_generic_localization red model π nz small
    letI := Katz.FormalSpecialization.tateTopology par T
    DenseRange (chart).restrict := by
  letI : Algebra L[X] S := (coordinate v a r).toAlgebra
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  letI := Katz.FormalSpecialization.tateTopology par T
  letI := (Katz.FormalSpecialization.tateBasis par T).toRingFilterBasis.isTopologicalRing
  exact @tensor_dense L[X] S A _ _ _ _ _ _ _ _ coordinate_dense
    (chart_scalar_continuous red model π nz small)

end Katz.GaussChartSpecialization
