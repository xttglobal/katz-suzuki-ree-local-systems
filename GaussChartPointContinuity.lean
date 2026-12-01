/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartCompletedPoint
import GaussChartDenseRestriction

/-! Evaluation in the completed residue field of a continuous valuation
is continuous. Ground constants map continuously into the Tate chart. -/
noncomputable section
namespace Katz.ValuedPoint
open ValuationSpectrum Valued Topology Filter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 850000
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

private theorem continuous_of_value_open {E Δ : Type} [Field E] [LinearOrderedCommGroupWithZero Δ]
    [Valued E Δ] (f : R →+* E) (v : Valuation R Δ) (isCont : v.IsContinuous)
    (agree : ∀ a, (Valued.v : Valuation E Δ) (f a) = v a) : Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt,map_zero]
  apply (Valued.hasBasis_nhds_zero E Δ).tendsto_right_iff.mpr
  intro γ _
  simp only [Filter.eventually_iff,Set.mem_setOf_eq,Valuation.restrict_lt_iff_lt_embedding,agree]
  apply (isCont _).mem_nhds
  change v 0 < _
  rw [map_zero]
  exact pos_iff_ne_zero.mpr ((γ.isUnit.map MonoidWithZeroHom.ValueGroup₀.embedding).ne_zero)

theorem evaluation_continuous (w : ValuationSpectrum R) (h : w.IsContinuous) :
    Continuous (evaluation w) := by
  letI := pointField w
  letI := pointGroup w
  letI := pointValued w
  exact continuous_of_value_open (evaluation w) (canonicalValuation R w) h (evaluation_value w)

end Katz.ValuedPoint
namespace Katz.GaussChartSpecialization
open Polynomial Ladic Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 1050000
set_option quotPrecheck false
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
  (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
  (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "T" => finitePullback v a r A
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "par" => chartUniformizer v c unit D π small
local notation "base" => (algebraMap L[X] A).comp (C : L →+* L[X])

theorem groundConstant_isometry : Isometry (fun s : WithAbs (valuationRealAbsoluteValue v) =>
    polynomialUnitGaussEmbedding v (C s.ofAbs)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub (polynomialUnitGaussEmbedding v),← map_sub (C : L →+* L[X]),polynomialUnitGaussEmbedding_norm]
  rw [Polynomial.gaussNorm_C]
  rfl

theorem chart_ground_continuous :
    letI := (chart).generic.toAlgebra
    letI := canonicalChart_generic_localization red model π nz small
    letI := Katz.FormalSpecialization.tateTopology par T
    Continuous (fun s : WithAbs (valuationRealAbsoluteValue v) => (chart).restrict (base s.ofAbs)) := by
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  letI := Katz.FormalSpecialization.tateTopology par T
  exact ((chart_scalar_continuous red model π nz small).comp (groundConstant_isometry (v := v)).continuous).congr
    (fun s => (chart_restrict_constant red model s.ofAbs).symm)

end Katz.GaussChartSpecialization
