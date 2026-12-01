/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecializationTransport

/-! The specialization to the smooth residue curve commutes with each
semilinear transition, including transitions permuting components. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct AlgebraicGeometry Katz.FormalSpecialization
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {constants : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (constants x) = 1}

private theorem radicalHomeomorph_contract {R : Type*} [CommRing R] (I : Ideal R)
    (P : PrimeSpectrum (R ⧸ I)) :
    PrimeSpectrum.comap (Ideal.Quotient.mk I.radical) (radicalSpecHomeomorph I P) =
      PrimeSpectrum.comap (Ideal.Quotient.mk I) P := by
  let f := Ideal.Quotient.factor I.le_radical
  have eq : f.comp (Ideal.Quotient.mk I) = Ideal.Quotient.mk I.radical := rfl
  have cancel : PrimeSpectrum.comap f (radicalSpecHomeomorph I P) = P :=
    (radicalSpecHomeomorph I).symm_apply_apply P
  rw [← eq, PrimeSpectrum.comap_comp_apply, cancel]

section Chart
variable {a : L} {r : Lˣ} {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
  (red : GaussSectionReduction v constants unit) (model : ChartModelEquiv v constants a r A D)
local notation "q" => (canonicalChartModel v constants a r A D unit red model).reduce

theorem canonicalChart_reduce_surj : Function.Surjective q := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants unit).toAlgebra
  intro y
  refine ⟨1 ⊗ₜ[k[X]] y, ?_⟩
  change (Algebra.TensorProduct.lid k[X] D) ((Algebra.TensorProduct.map _ _) (1 ⊗ₜ[k[X]] y)) = y
  simp

variable [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
  (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "par" => chartUniformizer v constants unit D π small
local notation "Idef" => Ideal.span {par}

theorem chartSpecialization_contract :
    letI := (Idef).adicTopology
    ∀ w : Katz.FormalSpecialization.genericPoints par, PrimeSpectrum.comap q (genericToResidueCurve red model π nz small w) = center par w := by
  letI := (Idef).adicTopology
  letI := boundedChartAdicRing v constants unit D π nz small
  intro w
  let e := canonicalChart_reducedSpecialFiber red model π nz small
  let h := radicalSpecHomeomorph Idef
  let P : PrimeSpectrum (boundedConstantPullback v constants unit D ⧸ Idef) := specialization par w
  have ring : e.symm.toRingHom.comp q = Ideal.Quotient.mk (Idef).radical := by
    apply RingHom.ext
    intro x
    apply e.injective
    change e (e.symm (q x)) = _
    rw [e.apply_symm_apply]
    rfl
  change PrimeSpectrum.comap q (PrimeSpectrum.comap e.symm.toRingHom (h P)) = _
  rw [← PrimeSpectrum.comap_comp_apply, ring]
  exact (radicalHomeomorph_contract Idef P).trans (specialization_center par w)

end Chart

section Transition
variable {ι : Type} {centres : ι → L} {scales : ι → Lˣ}
  {A : Type} [CommRing A] [Algebra L[X] A]
  {D : ι → Type} [(i : ι) → CommRing (D i)] [(i : ι) → Algebra k[X] (D i)]
  (red : GaussSectionReduction v constants unit)
  (model : ∀ i, ChartModelEquiv v constants (centres i) (scales i) A (D i))
local notation "chart" => fun i => canonicalChartModel v constants (centres i) (scales i) A (D i) unit red (model i)
variable (t : ChartModelTransition (fun i => canonicalChartModel v constants (centres i) (scales i) A (D i) unit red (model i))) (i : ι) (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "param" => fun j => chartUniformizer v constants unit (D j) π small
local notation "dom" => fun j => @Katz.FormalSpecialization.genericPoints _ _ (Ideal.span {param j}).adicTopology (param j)

include red model t nz in
theorem chartTransition_parameters :
    t.integral i (param (t.permutation i)) ∈ (Ideal.span {param i}).radical ∧
    param i ∈ (Ideal.span {t.integral i (param (t.permutation i))}).radical := by
  let p : ι := t.permutation i
  let e : boundedConstantPullback v constants unit (D p) ≃+* boundedConstantPullback v constants unit (D i) := t.integral i
  have square (x) : t.residue i ((chart p).reduce x) = (chart i).reduce (e x) := RingHom.congr_fun (t.residueSquare i) x
  have zero (j) := canonicalChart_uniformizer_reduces red (model j) π small
  constructor
  · apply canonicalChart_ker_le_radical red (model i) π nz small
    change (chart i).reduce (e (param p)) = 0
    exact (square _).symm.trans ((congrArg (t.residue i) (zero p)).trans (map_zero _))
  · have h : e.symm (param i) ∈ (Ideal.span {param p}).radical := by
      apply canonicalChart_ker_le_radical red (model p) π nz small
      apply (t.residue i).injective
      change t.residue i ((chart p).reduce (e.symm (param i))) = _
      rw [show t.residue i ((chart p).reduce (e.symm (param i))) = (chart i).reduce (e (e.symm (param i))) from square _,
        e.apply_symm_apply, zero, map_zero]
    obtain ⟨m,hm⟩ := h
    obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp hm
    refine ⟨m,Ideal.mem_span_singleton.mpr ⟨e x,?_⟩⟩
    simpa only [map_pow,map_mul,e.apply_symm_apply] using congrArg e hx

def analyticChartTransition : ContinuousMap (dom i) (dom (t.permutation i)) := by
  let cert := chartTransition_parameters red model t i π nz small
  exact @genericPullback _ _ _ _ (Ideal.span {param (t.permutation i)}).adicTopology
    (Ideal.span {param i}).adicTopology _ _ (t.integral i).toRingHom
    (canonicalChart_integral_bicontinuous red model t i π nz small).1 cert.1 cert.2

variable [(i : ι) → Module.Free k[X] (D i)] [(i : ι) → Module.Finite k[X] (D i)] [(i : ι) → IsReduced (D i)]

theorem chartSpecialization_naturality (w : dom i) :
    genericToResidueCurve red (model (t.permutation i)) π nz small (analyticChartTransition red model t i π nz small w) =
      PrimeSpectrum.comap (t.residue i).toRingHom (genericToResidueCurve red (model i) π nz small w) := by
  letI : TopologicalSpace (boundedConstantPullback v constants unit (D i)) := (Ideal.span {param i}).adicTopology
  letI : TopologicalSpace (boundedConstantPullback v constants unit (D (t.permutation i))) := (Ideal.span {param (t.permutation i)}).adicTopology
  apply PrimeSpectrum.comap_injective_of_surjective _ (canonicalChart_reduce_surj red (model (t.permutation i)))
  rw [chartSpecialization_contract, ← PrimeSpectrum.comap_comp_apply, t.residueSquare,
    PrimeSpectrum.comap_comp_apply, chartSpecialization_contract]
  apply PrimeSpectrum.ext
  ext x
  change x ∈ centerIdeal _ _ ↔ t.integral i x ∈ centerIdeal _ _
  rw [center_mem_iff,center_mem_iff]
  change (¬w.val.vle (t.integral i 1) (t.integral i x)) ↔ _
  rw [map_one]

end Transition
end Katz.GaussChartSpecialization
