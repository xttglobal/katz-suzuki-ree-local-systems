/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachSmallIdentification
import GaussChartBanachSmallCohomology
import GaussChartBanachNaturalCohomology

/-! On a strict analytic test the cohomology of the ordinary small
étale site of its complete Tate pair is the cohomology of the big
analytic slice. The comparison is natural in all coefficients and
uses the explicit base-change geometry of Huber pairs. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Katz.Affinoid Ladic
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
universe u
variable {L : Type} [Field L] {v : Valuation L NNReal} {P : Scheme.{0}} {p : P ⟶ Spec (.of L)}
variable (U : (StrictTests v p)ᵒᵖ) (geo : StrictEtaleGeometry v)
local notation "N" => U.unop.obj.1
local notation "K" => (strictTopology v p).over U
local notation "J" => TatePair.etaleTopology U.unop.obj.1

def pairBigInclusion : (TatePair.Neighborhood N)ᵒᵖ ⥤ Over U :=
  (smallPairSiteEquivalence U geo).inverse ⋙ (standardTestsOver U).ι

theorem pairBig_continuous : (pairBigInclusion U geo).IsContinuous J K := by
  letI := pairSite_continuous U geo
  letI := smallOver_continuous_of_geometry U geo
  exact Functor.isContinuous_comp _ _ J (smallOverTopology U) K

theorem pairBig_cocontinuous : (pairBigInclusion U geo).IsCocontinuous J K := by
  let e := smallPairSiteEquivalence U geo
  letI : e.symm.functor.IsContinuous J (smallOverTopology U) := pairSite_continuous U geo
  letI : e.symm.inverse.IsContinuous (smallOverTopology U) J := smallSite_continuous U geo
  let dense := TatePair.siteEquivalence_dense e.symm J (smallOverTopology U)
  letI : e.inverse.IsCocontinuous J (smallOverTopology U) := ⟨fun {X S} hs => by
    apply (dense.functorPushforward_mem_iff).mp
    change (S.functorPullback e.inverse).functorPushforward e.inverse ∈ (smallOverTopology U) (e.inverse.obj X)
    rwa [(Sieve.essSurjFullFunctorGaloisInsertion e.inverse X).l_u_eq S]⟩
  letI := smallOver_cocontinuous U (strictCoverBaseChange_of_geometry geo)
  exact isCocontinuous_comp e.inverse (standardTestsOver U).ι J (smallOverTopology U)

theorem pairBig_flat : RepresentablyFlat (pairBigInclusion U geo) := by
  letI := smallOver_flat (U := U) geo
  exact inferInstanceAs (RepresentablyFlat ((smallPairSiteEquivalence U geo).inverse ⋙ (standardTestsOver U).ι))

def pairBig_terminal : IsTerminal ((pairBigInclusion U geo).obj (op (TatePair.fullNeighborhood N))) := by
  let e := smallPairSiteEquivalence U geo
  let T := op (TatePair.fullNeighborhood N)
  have h : IsTerminal (e.inverse.obj T) := IsTerminal.isTerminalObj e.inverse T (TatePair.fullNeighborhood_initial N).op
  let iso := (standardTestsOver U).ι.mapIso (h.uniqueUpToIso (smallOver_isTerminal U))
  exact IsTerminal.ofIso Over.mkIdTerminal iso.symm

def pairBigRestriction : Sheaf K Ab.{1} ⥤ Sheaf J Ab.{1} :=
  letI := pairBig_continuous U geo
  (pairBigInclusion U geo).sheafPushforwardContinuous Ab.{1} J K

def pairBigCohomology (n : ℕ) :
    pairBigRestriction U geo ⋙ Sheaf.functorH.{1,1} J n ≅ Sheaf.functorH.{1,1} K n := by
  letI := pairBig_continuous U geo
  letI := pairBig_cocontinuous U geo
  letI := pairBig_flat U geo
  exact siteRestrictionCohomologyIso J _ K (TatePair.fullNeighborhood_initial N).op (pairBig_terminal U geo) n

def pairBigConstantCohomology (n : ℕ) :
    constantSheaf J Ab.{1} ⋙ Sheaf.functorH.{1,1} J n ≅ constantSheaf K Ab.{1} ⋙ Sheaf.functorH.{1,1} K n := by
  letI := pairBig_continuous U geo
  letI := pairBig_cocontinuous U geo
  letI := pairBig_flat U geo
  exact siteConstantCohomologyIso J _ K (TatePair.fullNeighborhood_initial N).op (pairBig_terminal U geo) n

def pairBigSupportedCohomology (V : (TatePair.Neighborhood N)ᵒᵖ) (h : IsSubterminal V)
    (h' : IsSubterminal ((pairBigInclusion U geo).obj V)) (n : ℕ) :
    supportedConstants V h J ⋙ Sheaf.functorH.{1,1} J n ≅
      supportedConstants ((pairBigInclusion U geo).obj V) h' K ⋙ Sheaf.functorH.{1,1} K n := by
  let F := pairBigInclusion U geo
  letI := pairBig_continuous U geo
  letI := pairBig_cocontinuous U geo
  letI : F.Full := inferInstanceAs (((smallPairSiteEquivalence U geo).inverse ⋙ (standardTestsOver U).ι).Full)
  letI : F.Faithful := inferInstanceAs (((smallPairSiteEquivalence U geo).inverse ⋙ (standardTestsOver U).ι).Faithful)
  let e := siteRestrictionSupportedConstant F J K V h h'
  exact Functor.isoWhiskerRight e.symm _ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pairBigCohomology U geo n)

end Katz.AnalyticSite
