/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartHuberPair
import GaussChartAdicComplete
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! A complete separated principal adic ring injects into its Tate
localization when the parameter is a nonzerodivisor. The ring of
definition is a complete open additive subgroup, so the whole Tate
ring is complete and separated for its natural additive uniformity. -/
noncomputable section
namespace Katz.FormalSpecialization
open Ladic Polynomial Topology Filter ValuationSpectrum
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

theorem complete_of_complete_open_addSubgroup {G : Type*} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G]
    (U : AddSubgroup G) (opens : IsOpen (U:Set G)) (complete : IsComplete (U:Set G)) : CompleteSpace G where
  complete {f} hf := by
    haveI : f.NeBot := hf.1
    obtain ⟨x,hx⟩ : ∃ x : G, ∀ᶠ y in f, y-x ∈ U := by
      have nh := opens.mem_nhds U.zero_mem
      rw [cauchy_iff_le,uniformity_eq_comap_nhds_zero,← tendsto_iff_comap] at hf
      exact (hf.eventually_mem nh).curry.exists
    have shifted := hf.map (uniformContinuous_id.sub (uniformContinuous_const (b := x)))
    obtain ⟨l,_,hl⟩ := complete _ shifted (show Filter.map (fun y : G => y-x) f ≤ 𝓟 (U:Set G) from Filter.le_principal_iff.mpr hx)
    have converge : Tendsto (fun y : G => y-x) f (𝓝 l) := hl
    refine ⟨l+x,?_⟩
    change Tendsto (fun y : G => y) f (𝓝 (l+x))
    simpa only [sub_add_cancel] using converge.add_const x

variable {R : Type*} [CommRing R] (π : R) (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.Away π T]
local notation "ι" => algebraMap R T
local notation "R₀" => (algebraMap R T).range

/-- The additive uniformity of the Tate topology. -/
abbrev tateUniformSpace : UniformSpace T := by
  letI : TopologicalSpace T := tateTopology π T
  letI : IsTopologicalRing T := (tateBasis π T).toRingFilterBasis.isTopologicalRing
  exact IsTopologicalAddGroup.rightUniformSpace T

theorem tateUniformSpace_compatible : letI := tateUniformSpace π T; IsUniformAddGroup T := by
  letI := tateTopology π T
  letI := (tateBasis π T).toRingFilterBasis.isTopologicalRing
  exact isUniformAddGroup_of_addCommGroup

theorem completeTateLocalization [IsAdicComplete (Ideal.span {π}) R] (inj : Function.Injective ι) :
    letI := tateUniformSpace π T
    CompleteSpace T ∧ T2Space T := by
  letI := tateUniformSpace π T
  letI := tateUniformSpace_compatible π T
  letI : IsTopologicalRing T := (tateBasis π T).toRingFilterBasis.isTopologicalRing
  let e : R ≃+* R₀ := RingEquiv.ofBijective (ι).rangeRestrict ⟨fun _ _ h => inj (congrArg Subtype.val h),
    fun ⟨b,⟨a,ha⟩⟩ => ⟨a,Subtype.ext ha⟩⟩
  let J := (Ideal.span {π}).map e.toRingHom
  have closedR : IsAdicComplete J R₀ := (IsAdicComplete.congr_ringEquiv (Ideal.span {π}) e).mpr inferInstance
  have ad : IsAdic J := by
    change IsAdic ((Ideal.span {π}).map e.toRingHom)
    rw [Ideal.map_span,Set.image_singleton]
    exact (principalTatePair π T).isAdic
  letI : IsUniformAddGroup R₀ := inferInstanceAs (IsUniformAddGroup (R₀).toAddSubgroup)
  obtain ⟨comp,sep⟩ := ad.isAdicComplete_iff.mp closedR
  letI : CompleteSpace R₀ := comp
  letI : T2Space R₀ := sep
  have opens : IsOpen (R₀ : Set T) := tateMap_range_open π T
  have closed : IsClosed (R₀ : Set T) := (R₀).toAddSubgroup.isClosed_of_isOpen opens
  have compl : IsComplete (R₀ : Set T) := by
    change IsComplete {x : T | x ∈ R₀}
    simpa only [Subtype.range_coe_subtype,Set.setOf_mem_eq] using
      (isUniformEmbedding_subtype_val (p := fun x : T => x ∈ R₀)).isUniformInducing.isComplete_range
  refine ⟨complete_of_complete_open_addSubgroup (R₀).toAddSubgroup opens compl,?_⟩
  apply IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr
  have hc := closed.isClosedEmbedding_subtypeVal.isClosedMap ({0}:Set R₀) (isClosed_singleton (x := (0:R₀)))
  simpa using hc

end Katz.FormalSpecialization

namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct Katz.FormalSpecialization
open scoped TensorProduct
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1450000
variable {L k A D : Type} [Field L] [Field k] [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    {v : Valuation L NNReal} {c : k →+* L} {unit : ∀ s : k, s ≠ 0 → v (c s) = 1}
    {a : L} {r : Lˣ} (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
local notation "O" => integralGauss v
local notation "S" => unitGaussCompletion v
local notation "B" => boundedConstantPullback v c unit D
local notation "T" => finitePullback v a r A
local notation "chart" => canonicalChartModel v c a r A D unit red model

theorem chart_generic_injective [Module.Flat k[X] D] : Function.Injective (chart).generic := by
  letI : Algebra k[X] O := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] S := ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  let i : O →ₐ[k[X]] S := {toRingHom := (O).subtype,commutes' := fun _ => rfl}
  have hi : Function.Injective i.toLinearMap := Subtype.val_injective
  have tens := Module.Flat.rTensor_preserves_injective_linearMap (M := D) i.toLinearMap hi
  apply model.symm.injective.comp
  exact tens

variable [Module.Free k[X] D] [Module.Finite k[X] D] (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "par" => chartUniformizer v c unit D π small

theorem chartTate_complete :
    letI := (chart).generic.toAlgebra
    letI := canonicalChart_generic_localization red model π nz small
    letI := tateUniformSpace par T
    CompleteSpace T ∧ T2Space T := by
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  letI := boundedChart_complete v c unit D π nz small
  exact completeTateLocalization par T (chart_generic_injective red model)

end Katz.GaussChartSpecialization
