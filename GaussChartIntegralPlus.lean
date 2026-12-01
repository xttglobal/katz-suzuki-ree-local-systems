/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartTateSpa
import Mathlib.RingTheory.Valuation.Integral

/-! Taking the integral closure of the ring of definition leaves the adic
spectrum unchanged. The resulting space is Spa(T,T⁺) with the usual
integrally closed ring of integral elements. -/
noncomputable section
namespace Katz.FormalSpecialization
open ValuationSpectrum Topology
variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] [TopologicalSpace T]

theorem spa_integralClosure :
    Spa T (integralClosure R T).toSubring = Spa T ((⊤ : Subring R).map (algebraMap R T)) := by
  ext w
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact h.2 _ (isIntegral_algebraMap (x := x))
  · intro h
    refine ⟨h.1,?_⟩
    letI := w.toValuativeRel
    let v := ValuativeRel.valuation T
    have b (x : R) : v (algebraMap R T x) ≤ 1 := by
      have le := h.2 _ (show algebraMap R T x ∈ (⊤ : Subring R).map (algebraMap R T) from ⟨x,trivial,rfl⟩)
      simpa only [map_one] using v.vle_iff_le.mp le
    let e := (algebraMap R T).codRestrict v.integer b
    intro x hx
    change IsIntegral R x at hx
    have integral : IsIntegral v.integer x :=
      IsIntegral.map_of_comp_eq e (RingHom.id T) (RingHom.ext fun _ => rfl) hx
    apply v.vle_iff_le.mpr
    rw [map_one]
    exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp integral

end Katz.FormalSpecialization

namespace Katz.GaussChartSpecialization
open Ladic Polynomial AlgebraicGeometry Katz.FormalSpecialization ValuationSpectrum
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 135000
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
  (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
  (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "B" => boundedConstantPullback v c unit D
local notation "T" => finitePullback v a r A
local notation "par" => chartUniformizer v c unit D π small
local notation "chart" => canonicalChartModel v c a r A D unit red model

/-- On the original chart algebra, the generic open of the formal spectrum is
canonically homeomorphic to the adic spectrum of the completed finite pullback. -/
def boundedChartTateHomeomorph :
    letI := (Ideal.span {par}).adicTopology
    letI := (chart).generic.toAlgebra
    letI := canonicalChart_generic_localization red model π nz small
    letI := tateTopology par T
    Katz.FormalSpecialization.genericPoints par ≃ₜ (Spa T (integralClosure B T).toSubring) := by
  letI := (Ideal.span {par}).adicTopology
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  letI := tateTopology par T
  exact (genericTateHomeomorph par T rfl).trans (Homeomorph.setCongr (@spa_integralClosure B T _ _ _ _).symm)

end Katz.GaussChartSpecialization
