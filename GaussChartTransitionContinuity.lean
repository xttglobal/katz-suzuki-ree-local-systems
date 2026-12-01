/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-! Continuity of the integral part of a Gauss chart transition. The ideal
of all strictly small elements of a nondiscrete valuation ring need not
define the valuation topology by its powers. We use the powers of a single
nonzero topologically nilpotent scalar instead. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic Algebra.TensorProduct
open scoped TensorProduct
variable {L k : Type} [Field L] [Field k]

private theorem norm_constant (v : Valuation L NNReal) (c : L) :
    ‖polynomialUnitGaussEmbedding v (C c)‖ = (v c : ℝ) := by
  rw [polynomialUnitGaussEmbedding_norm, gaussNorm_C]
  rfl

/-- A nonzero scalar of strict norm gives an ideal of definition. -/
def gaussUniformizer (v : Valuation L NNReal) (π : L) (small : v π < 1) : integralGauss v :=
  ⟨polynomialUnitGaussEmbedding v (C π), by
    change ‖polynomialUnitGaussEmbedding v (C π)‖ ≤ 1
    rw [norm_constant]
    exact_mod_cast small.le⟩

private theorem base_ker_le_radical (v : Valuation L NNReal) (constants : k →+* L)
    (unit : ∀ x : k, x ≠ 0 → v (constants x) = 1) (red : GaussSectionReduction v constants unit)
    (π : L) (nz : π ≠ 0) (small : v π < 1) :
    RingHom.ker red.reduce ≤ (Ideal.span {gaussUniformizer v π small}).radical := by
  letI : NormOneClass (unitGaussCompletion v) := ⟨unitGaussCoordinateNorm_one v⟩
  intro x hx
  rw [red.kernel] at hx
  change ‖(x : unitGaussCompletion v)‖ < 1 at hx
  have pos : 0 < (v π : ℝ) := by exact_mod_cast (v.pos_iff.mpr nz)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos hx
  let F := (polynomialUnitGaussEmbedding v).comp (Polynomial.C : L →+* L[X])
  have invNorm : ‖F π⁻¹‖ = (v π : ℝ)⁻¹ := by
    change ‖polynomialUnitGaussEmbedding v (C π⁻¹)‖ = _
    rw [norm_constant, map_inv₀, NNReal.coe_inv]
  let q := F π⁻¹ * (x : unitGaussCompletion v)^n
  have bounded : ‖q‖ ≤ 1 := by
    calc
      ‖q‖ ≤ ‖F π⁻¹‖ * ‖(x : unitGaussCompletion v)^n‖ := norm_mul_le _ _
      _ ≤ (v π : ℝ)⁻¹ * ‖(x : unitGaussCompletion v)‖^n := by
        rw [invNorm]
        exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (inv_nonneg.mpr pos.le)
      _ ≤ 1 := (inv_mul_le_iff₀ pos).mpr (by simpa using hn.le)
  refine ⟨n, Ideal.mem_span_singleton.mpr ⟨⟨q, bounded⟩, ?_⟩⟩
  apply Subtype.ext
  change _ = F π * (F π⁻¹ * _)
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ nz, map_one, one_mul]
  rfl

/-- The parameter as an element of the integral finite chart algebra. -/
def chartUniformizer (v : Valuation L NNReal) (constants : k →+* L)
    (unit : ∀ x : k, x ≠ 0 → v (constants x) = 1) (D : Type) [CommRing D] [Algebra k[X] D]
    (π : L) (small : v π < 1) : boundedConstantPullback v constants unit D := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants unit).toAlgebra
  exact (includeLeft : integralGauss v →ₐ[k[X]] integralGauss v ⊗[k[X]] D)
    (gaussUniformizer v π small)

section Chart
variable {v : Valuation L NNReal} {constants : k →+* L} {c : L} {r : Lˣ}
  {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
  {unit : ∀ x : k, x ≠ 0 → v (constants x) = 1}
  (red : GaussSectionReduction v constants unit) (model : ChartModelEquiv v constants c r A D)
  (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "chart" => canonicalChartModel v constants c r A D unit red model
local notation "param" => chartUniformizer v constants unit D π small

include nz in
/-- A kernel element becomes divisible by the chosen parameter after taking a
power. Right exactness of tensor product transfers this from the Gauss base
to the full chart, including disconnected smooth reductions. -/
theorem canonicalChart_ker_le_radical :
    RingHom.ker (chart).reduce ≤ (Ideal.span {param}).radical := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants unit).toAlgebra
  let f : integralGauss v →ₐ[k[X]] k[X] :=
    { toRingHom := red.reduce, commutes' := RingHom.congr_fun red.fixesSection }
  let incl := (includeLeft : integralGauss v →ₐ[k[X]] integralGauss v ⊗[k[X]] D)
  have surj : Function.Surjective f :=
    fun x => ⟨integralGaussConstants v constants unit x, RingHom.congr_fun red.fixesSection x⟩
  have ker : RingHom.ker (chart).reduce =
      (RingHom.ker f.toRingHom).map incl.toRingHom := by
    refine Eq.trans ?_ (Algebra.TensorProduct.rTensor_ker (R := k[X]) (C := D) f surj)
    ext x
    change (Algebra.TensorProduct.lid k[X] D) ((map f (AlgHom.id k[X] D)) x) = 0 ↔
      (map f (AlgHom.id k[X] D)) x = 0
    exact (Algebra.TensorProduct.lid k[X] D).map_eq_zero_iff
  rw [ker]
  calc
    _ ≤ Ideal.map incl.toRingHom (Ideal.span {gaussUniformizer v π small}).radical :=
      Ideal.map_mono (base_ker_le_radical v constants unit red π nz small)
    _ ≤ _ := by
      change _ ≤ (Ideal.span {incl.toRingHom (gaussUniformizer v π small)}).radical
      simpa only [Ideal.map_span, Set.image_singleton] using
        (Ideal.map_radical_le (f := incl.toRingHom) (I := Ideal.span {gaussUniformizer v π small}))

theorem canonicalChart_uniformizer_reduces : (chart).reduce param = 0 := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants unit).toAlgebra
  have h : red.reduce (gaussUniformizer v π small) = 0 := by
    change _ ∈ RingHom.ker red.reduce
    rw [red.kernel]
    change ‖polynomialUnitGaussEmbedding v (C π)‖ < 1
    rw [norm_constant]
    exact_mod_cast small
  change (Algebra.TensorProduct.lid k[X] D) ((Algebra.TensorProduct.map _ _
    (gaussUniformizer v π small ⊗ₜ[k[X]] (1 : D)))) = 0
  simp [Algebra.TensorProduct.map_tmul, h]

end Chart
/-- Continuity in principal adic topologies only requires the image of the
source parameter to lie in the radical of the target parameter ideal. -/
private theorem continuous_principal_adic {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (b : B) (c : C) (h : f b ∈ (Ideal.span {c}).radical) :
    @Continuous B C (Ideal.span {b}).adicTopology (Ideal.span {c}).adicTopology f := by
  letI : WithIdeal B := ⟨Ideal.span {b}⟩
  letI : WithIdeal C := ⟨Ideal.span {c}⟩
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero]
  apply ((Ideal.span {b}).hasBasis_nhds_zero_adic.tendsto_iff
    (Ideal.span {c}).hasBasis_nhds_zero_adic).mpr
  obtain ⟨m, hm⟩ := h
  intro n _
  refine ⟨m*n, trivial, ?_⟩
  intro x hx
  have hx' : b^(m*n) ∣ x := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_pow b (m*n)) ▸ hx)
  obtain ⟨y, rfl⟩ := hx'
  rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_mul, map_pow,
    pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.mp hm) n) _

/-- A semilinear transition preserving reduction lifts to a homeomorphism on
the bounded models. The forward and inverse use the same scalar parameter. -/
theorem canonicalChart_integral_bicontinuous
    {ι : Type} {v : Valuation L NNReal} {constants : k →+* L}
    {centres : ι → L} {scales : ι → Lˣ}
    {A : Type} [CommRing A] [Algebra L[X] A]
    {D : ι → Type} [(i : ι) → CommRing (D i)] [(i : ι) → Algebra k[X] (D i)]
    {unit : ∀ x : k, x ≠ 0 → v (constants x) = 1}
    (red : GaussSectionReduction v constants unit)
    (model : ∀ i, ChartModelEquiv v constants (centres i) (scales i) A (D i))
    (t : ChartModelTransition (fun i =>
      canonicalChartModel v constants (centres i) (scales i) A (D i) unit red (model i)))
    (i : ι) (π : L) (nz : π ≠ 0) (small : v π < 1) :
    let top (j : ι) := (Ideal.span {chartUniformizer v constants unit (D j) π small}).adicTopology
    @Continuous _ _ (top (t.permutation i)) (top i) (t.integral i) ∧
    @Continuous _ _ (top i) (top (t.permutation i)) (t.integral i).symm := by
  let par (j : ι) := chartUniformizer v constants unit (D j) π small
  let reduction (j : ι) :=
    (canonicalChartModel v constants (centres j) (scales j) A (D j) unit red (model j)).reduce
  have transport (x) : t.residue i (reduction (t.permutation i) x) =
      reduction i (t.integral i x) := RingHom.congr_fun (t.residueSquare i) x
  have zero (j : ι) : reduction j (par j) = 0 :=
    canonicalChart_uniformizer_reduces red (model j) π small
  constructor
  · apply continuous_principal_adic (t.integral i).toRingHom (par _) (par _)
    apply canonicalChart_ker_le_radical red (model i) π nz small
    change reduction i (t.integral i (par _)) = 0
    rw [← transport, zero, map_zero]
  · apply continuous_principal_adic (t.integral i).symm.toRingHom (par _) (par _)
    apply canonicalChart_ker_le_radical red (model (t.permutation i)) π nz small
    change reduction (t.permutation i) ((t.integral i).symm (par i)) = 0
    apply (t.residue i).injective
    rw [transport, RingEquiv.apply_symm_apply, zero, map_zero]

end Katz.GaussChartSpecialization
