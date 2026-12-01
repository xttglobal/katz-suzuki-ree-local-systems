/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SliceBaseChange
public import Ladic.CoefficientLiftLocal

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ Y) (U : Y.ProEt)

instance largeCoefficientOverPushforward_isRightAdjoint :
    (SheafOfModules.pushforward.{u + 1}
      (coefficientOver (coefficientBaseChange f (ULift.{u + 1} K)) U)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u + 1}
      (coefficientOver (coefficientBaseChange f (ULift.{u + 1} K)) U).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{0, u + 1, u, u + 1, u} _
  infer_instance

/-- Inverse image on the slice above a pro-étale covering object. -/
noncomputable def largeCoefficientPullbackOver :
    SheafOfModules.{u + 1} ((largeCoefficientRing Y K).over U) ⥤
      SheafOfModules.{u + 1}
        ((largeCoefficientRing X K).over ((proetaleBaseChange f).obj U)) :=
  SheafOfModules.pullback (coefficientOver (coefficientBaseChange f (ULift.{u + 1} K)) U)

/-- Geometric inverse image commutes with restriction to the covering object. -/
noncomputable def largeCoefficientPullbackRestrictionIso :
    largeCoefficientPullback K f ⋙
      SheafOfModules.overFunctor (largeCoefficientRing X K) ((proetaleBaseChange f).obj U) ≅
    SheafOfModules.overFunctor (largeCoefficientRing Y K) U ⋙ largeCoefficientPullbackOver K f U := by
  letI : (SheafOfModules.pushforward.{u + 1}
      (coefficientBaseChange f (ULift.{u + 1} K))).IsRightAdjoint :=
    largeCoefficientPushforward_isRightAdjoint K f
  exact pullbackRestrictionIso (coefficientBaseChange f (ULift.{u + 1} K)) U

/-- The slice inverse image preserves the coefficient line. -/
noncomputable def largeCoefficientPullbackOverUnitIso :
    (largeCoefficientPullbackOver K f U).obj
      (SheafOfModules.unit ((largeCoefficientRing Y K).over U)) ≅
    SheafOfModules.unit ((largeCoefficientRing X K).over ((proetaleBaseChange f).obj U)) := by
  haveI : (Over.post (X := U) (proetaleBaseChange f)).Final := inferInstance
  let e := asIso (SheafOfModules.pullbackObjUnitToUnit
    (coefficientOver (coefficientBaseChange f (ULift.{u + 1} K)) U))
  exact e

/-- Pullback preserves a specified local coefficient-line trivialization. -/
noncomputable def pullbackLiftedCoefficientModuleLocalLineIso
    (M : SheafOfModules.{u} (coefficientRing Y K))
    (e : M.over U ≅ SheafOfModules.unit ((coefficientRing Y K).over U)) :
    (pullbackLiftedCoefficientModule K f M).over ((proetaleBaseChange f).obj U) ≅
      SheafOfModules.unit ((largeCoefficientRing X K).over ((proetaleBaseChange f).obj U)) :=
  (largeCoefficientPullbackRestrictionIso K f U).app (liftCoefficientModule M) ≪≫
    (largeCoefficientPullbackOver K f U).mapIso (liftCoefficientModuleLocalLineIso M U e) ≪≫
      largeCoefficientPullbackOverUnitIso K f U
end Ladic

namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ Y)

/-- Inverse image of an original rank-one lisse coefficient sheaf is
rank-one lisse in the enlarged coefficient universe. -/
theorem pullbackLiftedCoefficientModule_isLisseOfRank_one
    (M : SheafOfModules.{u} (coefficientRing Y K)) (hM : IsLisseOfRank M 1) :
    IsLisseOfRank (pullbackLiftedCoefficientModule K f M) 1 := by
  obtain ⟨I, U, hU, hM⟩ := hM
  refine ⟨I, fun i => (proetaleBaseChange f).obj (U i),
    coversTop_baseChange (proetaleBaseChange f) hU, fun i => ?_⟩
  obtain ⟨e⟩ := hM i
  exact ⟨pullbackLiftedCoefficientModuleLocalLineIso K f (U i) M
    (e ≪≫ finiteFreeOneIso _) ≪≫ (finiteFreeOneIso _).symm⟩
end Ladic
