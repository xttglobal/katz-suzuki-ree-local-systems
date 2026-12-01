/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachSmallLimits
import GaussChartBanachOpenComparison

/-! Finite-level abelian sheaf cohomology on the big strict analytic
slice can be computed on standard étale neighborhoods. The only
geometric input concerns completed tensor products and étale maps of
strict Tate pairs. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry Katz.Affinoid Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
variable {L : Type} [Field L] {v : Valuation L NNReal} {P : Scheme.{0}} {p : P ⟶ Spec (.of L)}
variable (U : (StrictTests v p)ᵒᵖ) (geo : StrictEtaleGeometry v)

instance smallOverAbelianGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf (smallOverTopology U) Ab.{1}) := by
  have : EssentiallySmall.{1} (SmallOver U) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

instance bigOverAbelianGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf ((strictTopology v p).over U) Ab.{1}) := by
  have : EssentiallySmall.{1} (Over U) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

include geo in
theorem smallOver_continuous_of_geometry : (standardTestsOver U).ι.IsContinuous
    (smallOverTopology U) ((strictTopology v p).over U) := by
  letI : HasPullbacks (SmallOver U) := smallOver_hasPullbacks geo
  letI : PreservesLimitsOfShape WalkingCospan (standardTestsOver U).ι := smallOver_preservesPullbacks geo
  exact smallOver_continuous U (strictCoverBaseChange_of_geometry geo)

def smallOverRestriction : Sheaf ((strictTopology v p).over U) Ab.{1} ⥤ Sheaf (smallOverTopology U) Ab.{1} :=
  letI := smallOver_continuous_of_geometry U geo
  (standardTestsOver U).ι.sheafPushforwardContinuous Ab.{1} _ _

def smallOverCohomology (G : Sheaf ((strictTopology v p).over U) Ab.{1}) (n : ℕ) :
    ((smallOverRestriction U geo).obj G).H n ≃+ G.H n := by
  letI := smallOver_continuous_of_geometry U geo
  letI := smallOver_cocontinuous U (strictCoverBaseChange_of_geometry geo)
  letI := smallOver_flat (U := U) geo
  exact siteRestrictionCohomologyEquiv (standardTestsOver U).ι _ _ (smallOver_isTerminal U) Over.mkIdTerminal G n

def smallOverConstantCohomology (Λ : Ab.{1}) (n : ℕ) :
    ((constantSheaf (smallOverTopology U) _).obj Λ).H n ≃+
      ((constantSheaf ((strictTopology v p).over U) _).obj Λ).H n := by
  letI := smallOver_continuous_of_geometry U geo
  letI := smallOver_cocontinuous U (strictCoverBaseChange_of_geometry geo)
  exact (((Sheaf.functorH _ n).mapIso (siteRestrictionConstant (standardTestsOver U).ι _ _ Λ).symm).addCommGroupIsoToAddEquiv).trans
    (smallOverCohomology U geo _ n)

def smallOverSupportedCohomology (V : SmallOver U) (hv : IsSubterminal V) (hv' : IsSubterminal V.obj)
    (Λ : Ab.{1}) (n : ℕ) :
    ((supportedConstants V hv (smallOverTopology U)).obj Λ).H n ≃+
      ((supportedConstants V.obj hv' ((strictTopology v p).over U)).obj Λ).H n := by
  letI := smallOver_continuous_of_geometry U geo
  letI := smallOver_cocontinuous U (strictCoverBaseChange_of_geometry geo)
  let e := (siteRestrictionSupportedConstant (standardTestsOver U).ι (smallOverTopology U) ((strictTopology v p).over U) V hv hv').app Λ
  exact (((Sheaf.functorH _ n).mapIso e.symm).addCommGroupIsoToAddEquiv).trans
    (smallOverCohomology U geo _ n)

end Katz.AnalyticSite
