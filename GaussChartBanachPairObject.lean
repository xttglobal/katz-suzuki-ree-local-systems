/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachComplete
import GaussChartBanachTestFunctor
import GaussChartPointContinuity
import AffinoidEtaleSite

/-! The generic ring and integral elements are an object of the category
of complete Tate pairs. Morphisms out of that object represent the
closed rational disc. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial CategoryTheory ValuationSpectrum Katz.Affinoid Katz.FormalSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1550000
variable {L k A D : Type} [Field L] [Field k] [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ s : k, s ≠ 0 → v (c s) = 1} {a : L} {r : Lˣ}
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "S" => unitGaussCompletion v
local notation "B" => boundedConstantPullback v c unit D
local notation "T" => finitePullback v a r A
local notation "par" => chartUniformizer v c unit D π small
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "base" => (algebraMap L[X] A).comp (C : L →+* L[X])
local notation "z" => algebraMap L[X] A (discVariable a r)

def completedChartPair : TatePair := by
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  letI := tateUniformSpace par T
  letI := tateUniformSpace_compatible par T
  letI := (chartTate_complete red model π nz small).1
  letI := (chartTate_complete red model π nz small).2
  letI := principalTate_isTateRing par T
  exact {ring := T,plus := chartPlus red model,integralElements := principalTate_integralElements par T}

local notation "pair" => completedChartPair red model π nz small
variable (M : TatePair.{0}) (u : L →+* M.ring)
    (cont : Continuous (fun b : WithAbs (valuationRealAbsoluteValue v) => u b.ofAbs))
    (ground : ∀ b : v.valuationSubring, u b.val ∈ M.plus)
include cont ground in
theorem chartPair_hom_iff (e : A →+* M.ring) (over : e.comp base = u) :
    (∃! f : pair ⟶ M, f.map.comp (chart).restrict = e) ↔ e z ∈ M.plus := by
  have test := chart_completeHuberPair_universal red model π nz small u cont M.plus M.integralElements ground e over
  constructor
  · rintro ⟨f,eq,_⟩
    rw [← eq]
    exact f.integral _ (chartPlus_normalizedVariable red model)
  · intro inside
    obtain ⟨h,⟨cf,hp,eq⟩,unique⟩ := test.mpr inside
    let f : pair ⟶ M := {map := h,cont := cf,integral := fun _ ha => hp ha}
    exact ⟨f,eq,fun g hg => TatePair.Hom.ext (unique g.map ⟨g.cont,fun _ ha => g.integral _ ha,hg⟩)⟩

theorem chartPair_ground_continuous :
    @Continuous (WithAbs (valuationRealAbsoluteValue v)) (pair).ring inferInstance (pair).uniform.toTopologicalSpace
      (fun b => (chart).restrict (base b.ofAbs)) :=
  chart_ground_continuous red model π nz small

theorem chartPair_ground_integral (b : v.valuationSubring) : ((chart).restrict.comp base) b.val ∈ (pair).plus := by
  letI := (chart).generic.toAlgebra
  change (chart).restrict (algebraMap L[X] A (C b.val)) ∈ chartPlus red model
  rw [chart_restrict_constant,← chart_generic_groundScalar red model b]
  exact isIntegral_algebraMap

end Katz.GaussChartSpecialization
