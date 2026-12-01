/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChartIntegralClosure
import ReeFiniteChartDescent
import GaussChartBanachComplete

/-! Ordinary H¹ of each reduced residue chart injects into ordinary H¹ of
the spectrum of its generic Tate algebra. The argument descends finite
torsor sections to the integral model and then to its residue. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
local notation "g" => (canonicalChartModel v c a r A D unit red model).generic
local notation "q" => (canonicalChartModel v c a r A D unit red model).reduce
local notation "s" => residueSection (v := v) (c := c) (unit := unit) (D := D)

theorem boundedChartSpecial_finiteHOne_injective {ℓ : ℕ} [Fact ℓ.Prime]
    (torsors : FiniteHOneTorsorRepresentation ℓ) (m : ℕ) :
    Function.Injective (ellAdicFiniteCohomologyPullback
      (Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom s)) ℓ m 1) := by
  rw [← Spec.map_comp]
  exact finiteHOne_injective_of_closed_split_chart s g q (residueSection_splits red model)
    (chart_generic_injective red model) (boundedChart_integrallyClosed red model) torsors m

end Katz.GaussChartSpecialization
