/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachDomain
import GaussChartBanachIntegral
import GaussChartIntegralPlus

/-! The universal property for morphisms of affinoid pairs. A map on
the original curve lifts precisely if the normalized coordinate lies
in the chosen target ring of integral elements. The lift respects the
full integral closure of the formal model in its generic Tate ring. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct Topology Katz.FormalSpecialization ValuationSpectrum
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {L k A D E : Type} [Field L] [Field k] [NormedCommRing E] [IsUltrametricDist E] [CompleteSpace E]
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
local notation "base" => (algebraMap L[X] A).comp (C : L →+* L[X])
local notation "z" => algebraMap L[X] A (discVariable a r)

def chartPlus : Subring T :=
  letI := (chart).generic.toAlgebra
  (integralClosure B T).toSubring

theorem chartPlus_normalizedVariable : (chart).restrict z ∈ chartPlus red model := by
  letI : Algebra k[X] O := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] S := ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI := (chart).generic.toAlgebra
  let x : O := ⟨polynomialUnitGaussEmbedding v X,(unitGaussCoordinateNorm_X v).le⟩
  have eq : (chart).generic (algebraMap O B x) = (chart).restrict z := by
    rw [chart_restrict_polynomial,map_discVariable]
    change model.symm (Algebra.TensorProduct.map _ _ (x ⊗ₜ[k[X]] (1:D))) = _
    rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
    exact model.symm.commutes _
  rw [← eq]
  exact isIntegral_algebraMap (x := algebraMap O B x)

variable (P : Subring E) (plus : IsRingOfIntegralElements P) (ground : ∀ b : v.valuationSubring, u b.val ∈ P)
section IntegralImage
variable {F : Type} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] (vmap : L →+* F)
    (Q : Subring F) (integers : IsRingOfIntegralElements Q) (constants : ∀ b : v.valuationSubring, vmap b.val ∈ Q)
include integers constants in
theorem chartPlus_maps_to_integral (f : T →+* F) (cf : chartRingHomContinuous red model π nz small f)
    (e : A →+* F) (over : e.comp base = vmap) (res : f.comp (chart).restrict = e)
    (bounded : e z ∈ Q) : Set.MapsTo f (chartPlus red model) Q := by
  letI : Algebra k[X] O := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] S := ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  letI := tateTopology par T
  let g := f.comp (algebraMap S T)
  have cont : Continuous g := cf.comp (chart_scalar_continuous red model π nz small)
  have scal : g.comp coeff = vmap := by
    apply RingHom.ext
    intro b
    change f (algebraMap S T (coeff b)) = vmap b
    rw [← chart_restrict_constant red model]
    exact (RingHom.congr_fun res _).trans (RingHom.congr_fun over _)
  have coord : g (polynomialUnitGaussEmbedding v X) ∈ Q := by
    rw [← res,RingHom.comp_apply,chart_restrict_polynomial,map_discVariable] at bounded
    exact bounded
  let given := f.comp (chart).generic
  have scalarPlus (x : O) : given (algebraMap O B x) ∈ Q := by
    have ring : (chart).generic (algebraMap O B x) = algebraMap S T x.val := by
      change model.symm (Algebra.TensorProduct.map _ _ (x ⊗ₜ[k[X]] (1:D))) = _
      rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
      exact model.symm.commutes _
    change f ((chart).generic _) ∈ Q
    rw [ring]
    exact banachDisc_integral_image v vmap Q integers constants g cont scal coord x
  let d := (given.comp (algebraMap O B)).codRestrict Q scalarPlus
  have onModel (b : B) : given b ∈ Q :=
    integers.isIntegrallyClosed (given b) (IsIntegral.map_of_comp_eq d given (RingHom.ext fun _ => rfl) (Algebra.IsIntegral.isIntegral b))
  let l := given.codRestrict Q onModel
  intro t ht
  exact integers.isIntegrallyClosed (f t) (IsIntegral.map_of_comp_eq l f (RingHom.ext fun _ => rfl) ht)

end IntegralImage

include hu plus ground in
theorem chart_huberPair_universal (e : A →+* E) (over : e.comp base = u) :
    (∃! f : T →+* E, chartRingHomContinuous red model π nz small f ∧
      Set.MapsTo f (chartPlus red model) P ∧ f.comp (chart).restrict = e) ↔ e z ∈ P := by
  constructor
  · rintro ⟨f,⟨_,incl,res⟩,_⟩
    rw [← res]
    exact incl (chartPlus_normalizedVariable red model)
  · intro inside
    have bounded := (banachPowerBounded_iff_topological v u hu π nz small _).mpr (plus.subset_powerBounded inside)
    obtain ⟨f,cf,res⟩ := chartLift_exists red model π nz small u hu e over bounded
    have integral := chartPlus_maps_to_integral red model π nz small u P plus ground f cf e over res inside
    exact ⟨f,⟨cf,integral,res⟩,fun g h => chart_lifts_unique red model π nz small h.1 cf (h.2.2.trans res.symm)⟩

end Katz.GaussChartSpecialization
