/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartFlatness
import GaussChartTateTopology

/-! The scalar in the Tate localization is the given ground-field
uniformizer. Every bounded coefficient is the image of its integral
lift, with the same absolute value as in the ground field. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 155000
set_option maxHeartbeats 800000
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
  (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
local notation "disc" => unitGaussCompletion v
local notation "B" => boundedConstantPullback v c unit D
local notation "T" => finitePullback v a r A
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "coeff" => (polynomialUnitGaussEmbedding v).comp (C : L →+* L[X])

def boundedGroundScalar (x : v.valuationSubring) : B := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  exact (includeLeft : integralGauss v →ₐ[k[X]] integralGauss v ⊗[k[X]] D) (integralGaussCoefficient v x)

theorem chart_generic_groundScalar (x : v.valuationSubring) :
    (chart).generic (boundedGroundScalar (c := c) (unit := unit) (D := D) x) =
      algebraMap disc T (coeff (x : L)) := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] disc := ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  change model.symm (Algebra.TensorProduct.map _ _ (integralGaussCoefficient v x ⊗ₜ[k[X]] (1:D))) = _
  rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
  exact model.symm.commutes _

theorem chart_generic_parameter (π : L) (small : v π < 1) :
    (chart).generic (chartUniformizer v c unit D π small) =
      algebraMap disc T (coeff π) :=
  chart_generic_groundScalar red model ⟨π,small.le⟩

theorem chart_restrict_constant (x : L) :
    (chart).restrict (algebraMap L[X] A (C x)) = algebraMap disc T (coeff x) := by
  letI : Algebra L[X] disc := (coordinate v a r).toAlgebra
  change Algebra.TensorProduct.includeRight (algebraMap L[X] A (C x)) = _
  rw [AlgHom.commutes]
  change algebraMap disc T (coordinate v a r (C x)) = _
  simp [coordinate]

end Katz.GaussChartSpecialization
