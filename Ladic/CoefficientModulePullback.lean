/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SliceBaseChange
public import Ladic.ModulePullbackFiniteFree

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y : Scheme.{u}} (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ Y)

/-- Existence of geometric module inverse image in the sheafification universe. -/
instance coefficientModulePushforward_isRightAdjoint :
    (SheafOfModules.pushforward.{u + 1} (coefficientBaseChange f K)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u + 1}
      (coefficientBaseChange f K).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{0, u + 1, u, u + 1, u} _
  infer_instance

noncomputable def coefficientModulePullback :
    SheafOfModules.{u + 1} (coefficientRing Y K) ⥤
      SheafOfModules.{u + 1} (coefficientRing X K) :=
  SheafOfModules.pullback (coefficientBaseChange f K)

noncomputable def coefficientModulePullbackAdjunction :
    coefficientModulePullback K f ⊣ coefficientPushforward f K :=
  SheafOfModules.pullbackPushforwardAdjunction (coefficientBaseChange f K)

variable (U : Y.ProEt)

instance coefficientModuleOverPushforward_isRightAdjoint :
    (SheafOfModules.pushforward.{u + 1}
      (coefficientOver (coefficientBaseChange f K) U)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u + 1}
      (coefficientOver (coefficientBaseChange f K) U).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{0, u + 1, u, u + 1, u} _
  infer_instance

noncomputable def coefficientModulePullbackOver :
    SheafOfModules.{u + 1} ((coefficientRing Y K).over U) ⥤
      SheafOfModules.{u + 1}
        ((coefficientRing X K).over ((proetaleBaseChange f).obj U)) :=
  SheafOfModules.pullback (coefficientOver (coefficientBaseChange f K) U)

noncomputable def coefficientModulePullbackRestrictionIso :
    coefficientModulePullback K f ⋙
      SheafOfModules.overFunctor (coefficientRing X K) ((proetaleBaseChange f).obj U) ≅
    SheafOfModules.overFunctor (coefficientRing Y K) U ⋙
      coefficientModulePullbackOver K f U :=
  pullbackRestrictionIso (coefficientBaseChange f K) U

/-- Slice inverse image preserves the specified finite rank, also in rank zero. -/
noncomputable def coefficientModulePullbackOverFiniteFreeIso (r : ℕ) :
    (coefficientModulePullbackOver K f U).obj (finiteFree ((coefficientRing Y K).over U) r) ≅
      finiteFree ((coefficientRing X K).over ((proetaleBaseChange f).obj U)) r := by
  haveI : (Over.post (X := U) (proetaleBaseChange f)).Final := inferInstance
  exact modulePullbackFiniteFreeIso (coefficientOver (coefficientBaseChange f K) U) r

/-- Pull back a trivializing cover and each of its finite-free isomorphisms. -/
theorem coefficientModulePullback_isLisseOfRank
    (M : SheafOfModules.{u + 1} (coefficientRing Y K)) (r : ℕ)
    (hM : IsLisseOfRank M r) :
    IsLisseOfRank ((coefficientModulePullback K f).obj M) r := by
  obtain ⟨I, V, hV, hM⟩ := hM
  refine ⟨I, fun i => (proetaleBaseChange f).obj (V i),
    coversTop_baseChange (proetaleBaseChange f) hV, fun i => ?_⟩
  obtain ⟨e⟩ := hM i
  exact ⟨(coefficientModulePullbackRestrictionIso K f (V i)).app M ≪≫
    (coefficientModulePullbackOver K f (V i)).mapIso e ≪≫
      coefficientModulePullbackOverFiniteFreeIso K f (V i) r⟩
end Ladic
