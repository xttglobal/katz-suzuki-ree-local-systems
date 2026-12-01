/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartTransitionContinuity
import Mathlib.RingTheory.Localization.BaseChange

/-! Identifying the generic ring of the bounded Gauss model with its
localization at any nonzero scalar of strict norm. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic Algebra.TensorProduct
open scoped TensorProduct
set_option maxHeartbeats 1000000
variable {L k : Type} [Field L] [Field k]

theorem integralGauss_localization (v : Valuation L NNReal) (π : L) (nz : π ≠ 0)
    (small : v π < 1) :
    IsLocalization.Away (gaussUniformizer v π small) (unitGaussCompletion v) := by
  letI : NormOneClass (unitGaussCompletion v) := ⟨unitGaussCoordinateNorm_one v⟩
  let F := (polynomialUnitGaussEmbedding v).comp (Polynomial.C : L →+* L[X])
  have normπ : ‖F π‖ = (v π : ℝ) := by
    change ‖polynomialUnitGaussEmbedding v (C π)‖ = _
    rw [polynomialUnitGaussEmbedding_norm, gaussNorm_C]
    rfl
  apply IsLocalization.Away.mk
  · exact (isUnit_iff_ne_zero.mpr nz).map F
  · intro x
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (‖x‖ + 1)⁻¹)
      (show ‖F π‖ < 1 by rw [normπ]; exact_mod_cast small)
    refine ⟨n, ⟨x * F π ^ n, ?_⟩, rfl⟩
    change ‖x * F π ^ n‖ ≤ 1
    calc
      ‖x * F π ^ n‖ ≤ ‖x‖ * ‖F π‖ ^ n :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))
      _ ≤ (‖x‖ + 1) * (‖x‖ + 1)⁻¹ :=
        mul_le_mul (by linarith) hn.le (pow_nonneg (norm_nonneg _) n) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · intro a b eq
    exact ⟨0, congrArg (fun y => _ ^ 0 * y) (Subtype.ext eq)⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Localizing one tensor factor localizes the tensor product at the image
of the same element, with its specified tensor map as the structure map. -/
private theorem tensor_localization {R B T D : Type} [CommRing R] [CommRing B]
    [CommRing T] [CommRing D] [Algebra R B] [Algebra R T] [Algebra R D]
    (ι : B →ₐ[R] T) (b : B)
    (loc : letI := ι.toRingHom.toAlgebra; IsLocalization.Away b T) :
    letI := (Algebra.TensorProduct.map ι (AlgHom.id R D)).toRingHom.toAlgebra
    IsLocalization.Away ((includeLeft : B →ₐ[R] B ⊗[R] D) b) (T ⊗[R] D) := by
  letI : Algebra B T := ι.toRingHom.toAlgebra
  letI : IsLocalization.Away b T := loc
  letI : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  letI : Algebra (B ⊗[R] D) (T ⊗[R] D) := (Algebra.TensorProduct.map ι (AlgHom.id R D)).toRingHom.toAlgebra
  letI : IsScalarTower B (B ⊗[R] D) (T ⊗[R] D) := IsScalarTower.of_algebraMap_eq fun x => by
    change ι x ⊗ₜ[R] (1 : D) = (Algebra.TensorProduct.map ι (AlgHom.id R D)) (x ⊗ₜ[R] 1)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have h := IsLocalization.tensorProduct_tensorProduct R D (Submonoid.powers b) T
    (RingHom.ext fun x => by
      change (Algebra.TensorProduct.map ι (AlgHom.id R D)) (1 ⊗ₜ[R] x) = 1 ⊗ₜ[R] x
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl)
  change IsLocalization ((Submonoid.powers b).map (algebraMap B (B ⊗[R] D))) _ at h
  rwa [Submonoid.map_powers] at h

/-- This is the map from the bounded tensor product, conjugated by the
chosen Gauss chart isomorphism, not an abstract field-of-fractions map. -/
theorem canonicalChart_generic_localization
    {v : Valuation L NNReal} {constants : k →+* L} {c : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    {unit : ∀ x : k, x ≠ 0 → v (constants x) = 1}
    (red : GaussSectionReduction v constants unit) (model : ChartModelEquiv v constants c r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1) :
    letI := (canonicalChartModel v constants c r A D unit red model).generic.toAlgebra
    IsLocalization.Away (chartUniformizer v constants unit D π small) (finitePullback v c r A) := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants unit).toAlgebra
  letI : Algebra k[X] (unitGaussCompletion v) :=
    ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
  letI : IsScalarTower k[X] (integralGauss v) (unitGaussCompletion v) := IsScalarTower.of_algebraMap_eq'
    rfl
  let ι := IsScalarTower.toAlgHom k[X] (integralGauss v) (unitGaussCompletion v)
  let h := (Algebra.TensorProduct.map ι (AlgHom.id k[X] D)).toRingHom
  let B := integralGauss v ⊗[k[X]] D
  let T := unitGaussCompletion v ⊗[k[X]] D
  letI : Algebra B T := h.toAlgebra
  let par := chartUniformizer v constants unit D π small
  haveI : IsLocalization.Away par T :=
    tensor_localization (D := D) ι _ (integralGauss_localization v π nz small)
  letI : Algebra B (finitePullback v c r A) :=
    (canonicalChartModel v constants c r A D unit red model).generic.toAlgebra
  let e : T ≃ₐ[B] finitePullback v c r A :=
    { model.symm.toRingEquiv with commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv _ e

/-- The reduced special fibre modulo the same parameter is the original
residue algebra. The isomorphism is induced by the model's reduction map. -/
def canonicalChart_reducedSpecialFiber
    {v : Valuation L NNReal} {constants : k →+* L} {c : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D] [IsReduced D]
    {unit : ∀ x : k, x ≠ 0 → v (constants x) = 1}
    (red : GaussSectionReduction v constants unit) (model : ChartModelEquiv v constants c r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1) :
    (boundedConstantPullback v constants unit D ⧸
      (Ideal.span {chartUniformizer v constants unit D π small}).radical) ≃+* D := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants unit).toAlgebra
  let q := (canonicalChartModel v constants c r A D unit red model).reduce
  let param := chartUniformizer v constants unit D π small
  have surj : Function.Surjective q := by
    intro y
    refine ⟨1 ⊗ₜ[k[X]] y, ?_⟩
    change (Algebra.TensorProduct.lid k[X] D) ((Algebra.TensorProduct.map _ _)
      (1 ⊗ₜ[k[X]] y)) = y
    simp
  have mem : param ∈ RingHom.ker q := canonicalChart_uniformizer_reduces red model π small
  have ker : RingHom.ker q = (Ideal.span {param}).radical := by
    refine le_antisymm (canonicalChart_ker_le_radical red model π nz small) ?_
    intro x hx
    obtain ⟨n, hn⟩ := hx
    have hxn := ((RingHom.ker q).span_singleton_le_iff_mem.mpr mem) hn
    change q (x^n) = 0 at hxn
    rw [map_pow] at hxn
    exact isNilpotent_iff_eq_zero.mp ⟨n, hxn⟩
  exact (Ideal.quotEquivOfEq ker.symm).trans (q.quotientKerEquivOfSurjective surj)

end Katz.GaussChartSpecialization
