/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachTopologicalContinuity
import GaussChartBanachTopologicalEvaluation
import GaussChartBanachHuberPair

/-! Universal mapping property of a rational chart on complete Hausdorff
Huber pairs over the ground valued field, for the Tate topology and
integral closure. All target maps are continuous maps of pairs. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open ValuationSpectrum Ladic Polynomial Algebra.TensorProduct Topology Katz.FormalSpecialization
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {L k A D E : Type} [Field L] [Field k] [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsHuberRing E] [T0Space E] [CompleteSpace E]
    [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D] [Module.Finite k[X] D]
    {v : Valuation L NNReal} {c : k →+* L} {unit : ∀ s : k, s ≠ 0 → v (c s) = 1}
    {a : L} {r : Lˣ} (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1) (u : L →+* E) (cont : Continuous (fun b : WithAbs (valuationRealAbsoluteValue v) => u b.ofAbs))
local notation "S" => unitGaussCompletion v
local notation "T" => finitePullback v a r A
local notation "par" => chartUniformizer v c unit D π small
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "coeff" => (polynomialUnitGaussEmbedding v).comp (C : L →+* L[X])
local notation "base" => (algebraMap L[X] A).comp (C : L →+* L[X])

include cont in
theorem chart_continuous_lift_exists (e : A →+* E) (over : e.comp base = u)
    (bound : TopologicalRing.IsPowerBounded (e (algebraMap L[X] A (discVariable a r)))) :
    ∃ f : T →+* E, chartRingHomContinuous red model π nz small f ∧ f.comp (chart).restrict = e := by
  let z := e (algebraMap L[X] A (discVariable a r))
  let ev := topologicalDiscEvaluation v u cont z bound
  have sc : ev.comp coeff = u := by
    ext x
    change topologicalDiscEvaluation v u cont z bound (polynomialUnitGaussEmbedding v (C x)) = _
    rw [topologicalDiscEvaluation_polynomial,eval₂_C]
  let w := e.comp (algebraMap L[X] A)
  have constant (s : L) : w (C s) = u s := RingHom.congr_fun over s
  have eval : ev.comp (coordinate v a r) = w := by
    apply Polynomial.ringHom_ext
    · intro b
      change ev (coordinate v a r (C b)) = _
      rw [show coordinate v a r (C b) = coeff b by simp [coordinate]]
      exact (RingHom.congr_fun sc b).trans (constant b).symm
    · change topologicalDiscEvaluation v u cont z bound (coordinate v a r X) = _
      rw [topologicalDiscEvaluation_coordinate]
      have eq : z = u (↑r⁻¹:L) * (w X-u a) := by
        change w (C _ * (X-C a)) = _
        rw [map_mul,map_sub,constant,constant]
      rw [eq,← mul_assoc,← map_mul]
      simp
  letI : Algebra L[X] S := (coordinate v a r).toAlgebra
  letI : Algebra L[X] E := w.toAlgebra
  letI : Algebra S E := ev.toAlgebra
  letI : SMul L[X] S := Algebra.toSMul
  letI : IsScalarTower L[X] S E := IsScalarTower.of_algebraMap_eq' eval.symm
  let point : A →ₐ[L[X]] E := { toRingHom := e, commutes' := fun _ => rfl }
  let f := AlgHom.liftEquiv L[X] S A E point
  refine ⟨f.toRingHom,chart_continuous_over_disc red model π nz small _ ev (RingHom.ext f.commutes) (topologicalDiscEvaluation_cont v u cont z bound),?_⟩
  apply RingHom.ext
  intro b
  change AlgHom.liftEquiv L[X] S A E point (1 ⊗ₜ[L[X]] b) = e b
  rw [AlgHom.liftEquiv_tmul,one_smul]
  rfl

local notation "z" => algebraMap L[X] A (discVariable a r)
variable (P : Subring E) (plus : IsRingOfIntegralElements P) (ground : ∀ b : v.valuationSubring, u b.val ∈ P)

include cont plus ground in
theorem chart_completeHuberPair_universal (e : A →+* E) (over : e.comp base = u) :
    (∃! f : T →+* E, chartRingHomContinuous red model π nz small f ∧
      Set.MapsTo f (chartPlus red model) P ∧ f.comp (chart).restrict = e) ↔ e z ∈ P := by
  constructor
  · rintro ⟨f,⟨_,incl,res⟩,_⟩
    rw [← res]
    exact incl (chartPlus_normalizedVariable red model)
  · intro inside
    have bounded := plus.subset_powerBounded inside
    obtain ⟨f,cf,res⟩ := chart_continuous_lift_exists red model π nz small u cont e over bounded
    have integral := chartPlus_maps_to_integral red model π nz small u P plus ground f cf e over res inside
    exact ⟨f,⟨cf,integral,res⟩,fun g h => chart_lifts_unique red model π nz small h.1 cf (h.2.2.trans res.symm)⟩

end Katz.GaussChartSpecialization
