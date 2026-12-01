/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachChartPreimage
import ChartSpecializationCohomology
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory AlgebraicGeometry Ladic Opposite Katz.Affinoid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {L : Type} [Field L] (v : Valuation L NNReal) {P : Scheme.{0}} (p : P ⟶ Spec (.of L))
local notation "Jₚ" => strictTopology v p
local instance genericGroth {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) :
    IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} C := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
def ambientTestRestriction (U : (StrictTests v p)ᵒᵖ) (geo : StrictEtaleGeometry v) (Λ : Ab.{1}) (d : ℕ) :
    Sheaf.H.{1,1} ((constantSheaf Jₚ Ab.{1}).obj Λ) d →+
      Sheaf.H.{1,1} ((constantSheaf (TatePair.etaleTopology U.unop.obj.1) Ab.{1}).obj Λ) d := by
  letI := nativeTest_cocontinuous U geo
  exact geometricCohomology (nativeTestProjection U geo) _ _ Λ d
end Katz.AnalyticSite
