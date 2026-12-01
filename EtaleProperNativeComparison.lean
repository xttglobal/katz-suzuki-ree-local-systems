/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachNaturalCohomology
import Ladic.GlobalFiniteCyclicLiteralEtaleHOneLinear

/-! For finite first cohomology the passage from the pro-étale
coefficient system to constant coefficients on the big étale site
requires no algebraic/analytic comparison hypothesis. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable (P : Scheme.{0})
local notation "I" => Etale.forget P
local notation "J" => smallEtaleTopology P
local notation "K" => Scheme.etaleTopology.over P
local instance : IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} P.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
local instance : IsGrothendieckAbelian.{1} (Sheaf K Ab.{1}) := by
  have : EssentiallySmall.{1} (Over P) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
def smallBigEtaleConstants (i : ℕ) :
    constantSheaf J Ab.{1} ⋙ Sheaf.functorH.{1,1} J i ≅
      constantSheaf K Ab.{1} ⋙ Sheaf.functorH.{1,1} K i := by
  letI : (I).LocallyCoverDense K := Scheme.locallyCoverDense_of_le P (P := @AlgebraicGeometry.Etale) le_rfl
  letI : PreservesFiniteLimits I := inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.forget _ _ _))
  letI : RepresentablyFlat I := flat_of_preservesFiniteLimits _
  letI : (I).IsContinuous J K := by
    rw [Functor.isContinuous_iff_coverPreserving]
    exact (I).coverPreserving_restrictedTopology K
  letI : (I).IsCocontinuous J K := inferInstanceAs ((I).IsCocontinuous ((I).restrictedTopology K) K)
  exact siteConstantCohomologyIso J I K (terminalIsTerminal (C := P.Etale)) (isLimitOfHasTerminalOfPreservesLimit I) i

def nativeFiniteBigEtaleHOne (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) :
    Sheaf.H.{1,1} ((ellAdicFiniteConstantSystem P ℓ).obj (.op r)) 1 ≃+
      Sheaf.H.{1,1} ((constantSheaf K Ab.{1}).obj (AddCommGrpCat.of (ULift.{1} (ZMod (ℓ^r))))) 1 :=
  (globalFiniteCyclicLiteralEtaleHOneLinearEquiv P ℓ r).toAddEquiv.trans
    (((smallBigEtaleConstants P 1).app _).addCommGroupIsoToAddEquiv)
end Katz.AnalyticSite
