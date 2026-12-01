/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachContinuity

/-! The rational disc in a finite affine cover, on arbitrary complete
ultrametric Banach algebra tests over the ground field. Restriction
admits a unique continuous lift exactly when the normalized coordinate
is power-bounded. This also covers nonreduced affinoid test algebras. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct Topology Katz.FormalSpecialization
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

def discVariable {L : Type} [Field L] (a : L) (r : Lˣ) : L[X] := C (↑r⁻¹:L) * (X-C a)

theorem map_discVariable {L : Type} [Field L] (a : L) (r : Lˣ) (v : Valuation L NNReal) :
    coordinate v a r (discVariable a r) = polynomialUnitGaussEmbedding v X := by
  simp [coordinate,discVariable,← mul_assoc,← C_mul]

variable {L k A D E : Type} [Field L] [Field k] [NormedCommRing E] [IsUltrametricDist E] [CompleteSpace E]
    [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D] [Module.Finite k[X] D]
    {v : Valuation L NNReal} {c : k →+* L} {unit : ∀ s : k, s ≠ 0 → v (c s) = 1}
    {a : L} {r : Lˣ} (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1) (u : L →+* E) (hu : ∀ s : L, ‖u s‖ = (v s : ℝ))
local notation "S" => unitGaussCompletion v
local notation "T" => finitePullback v a r A
local notation "par" => chartUniformizer v c unit D π small
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "coeff" => (polynomialUnitGaussEmbedding v).comp (C : L →+* L[X])
local notation "base" => (algebraMap L[X] A).comp (C : L →+* L[X])

def chartRingHomContinuous {F : Type*} [CommRing F] [TopologicalSpace F] (f : T →+* F) : Prop :=
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  @Continuous _ _ (tateTopology par T) _ f

theorem chart_lifts_unique {F : Type*} [CommRing F] [TopologicalSpace F] [T2Space F] {f g : T →+* F} (cf : chartRingHomContinuous red model π nz small f)
    (cg : chartRingHomContinuous red model π nz small g)
    (restrict : f.comp (chart).restrict = g.comp (chart).restrict) : f = g := by
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  letI := tateTopology par T
  exact DFunLike.coe_injective ((chart_restriction_dense red model π nz small).equalizer cf cg (congrArg DFunLike.coe restrict))

theorem chart_restrict_polynomial (p : L[X]) :
    (chart).restrict (algebraMap L[X] A p) = algebraMap S T (coordinate v a r p) := by
  letI : Algebra L[X] S := (coordinate v a r).toAlgebra
  exact (includeRight : A →ₐ[L[X]] S ⊗[L[X]] A).commutes p

theorem chartLift_powerBounded (f : T →+* E) (cf : chartRingHomContinuous red model π nz small f)
    (e : A →+* E) (over : e.comp base = u) (res : f.comp (chart).restrict = e) :
    BanachPowerBounded (e (algebraMap L[X] A (discVariable a r))) := by
  let g := f.comp (algebraMap S T)
  have scal : g.comp coeff = u := by
    apply RingHom.ext
    intro b
    change f (algebraMap S T (coeff b)) = u b
    rw [← chart_restrict_constant red model,show f ((chart).restrict (algebraMap L[X] A (C b))) = _ from RingHom.congr_fun res _]
    exact RingHom.congr_fun over b
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  letI := tateTopology par T
  have cont : Continuous g := cf.comp (chart_scalar_continuous red model π nz small)
  have h := (unitGauss_variable_powerBounded v).map v π nz small coeff (unitGauss_scalar_isometry v) u g scal cont
  rw [← res,RingHom.comp_apply,chart_restrict_polynomial,map_discVariable]
  exact h

include hu in
theorem chartLift_exists (e : A →+* E) (over : e.comp base = u)
    (bound : BanachPowerBounded (e (algebraMap L[X] A (discVariable a r)))) :
    ∃ f : T →+* E, chartRingHomContinuous red model π nz small f ∧ f.comp (chart).restrict = e := by
  let z := e (algebraMap L[X] A (discVariable a r))
  let ev := banachDiscEvaluation v u hu z bound
  have sc : ev.comp coeff = u := by
    ext x
    change banachDiscEvaluation v u hu z bound (polynomialUnitGaussEmbedding v (C x)) = _
    rw [banachDiscEvaluation_polynomial,eval₂_C]
  let w := e.comp (algebraMap L[X] A)
  have constant (s : L) : w (C s) = u s := RingHom.congr_fun over s
  have eval : ev.comp (coordinate v a r) = w := by
    apply Polynomial.ringHom_ext
    · intro b
      change ev (coordinate v a r (C b)) = _
      rw [show coordinate v a r (C b) = coeff b by simp [coordinate]]
      exact (RingHom.congr_fun sc b).trans (constant b).symm
    · change banachDiscEvaluation v u hu z bound (coordinate v a r X) = _
      rw [banachDiscEvaluation_coordinate]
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
  refine ⟨f.toRingHom,chartRingHom_continuous red model π nz small u hu _ ev (RingHom.ext f.commutes) (banachDiscEvaluation_continuous v u hu z bound) sc,?_⟩
  apply RingHom.ext
  intro b
  change AlgHom.liftEquiv L[X] S A E point (1 ⊗ₜ[L[X]] b) = e b
  rw [AlgHom.liftEquiv_tmul,one_smul]
  rfl

include hu in
theorem chart_rationalDomain_universal (e : A →+* E) (over : e.comp base = u) :
    (∃! f : T →+* E, chartRingHomContinuous red model π nz small f ∧ f.comp (chart).restrict = e) ↔
    BanachPowerBounded (e (algebraMap L[X] A (discVariable a r))) := by
  constructor
  · rintro ⟨f,⟨cf,eq⟩,_⟩
    exact chartLift_powerBounded red model π nz small u f cf e over eq
  · intro h
    obtain ⟨f,cf,eq⟩ := chartLift_exists red model π nz small u hu e over h
    exact ⟨f,⟨cf,eq⟩,fun g hg => chart_lifts_unique red model π nz small hg.1 cf (hg.2.trans eq.symm)⟩

end Katz.GaussChartSpecialization
