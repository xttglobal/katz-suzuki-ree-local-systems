/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleModuleCoefficients
public import Ladic.ModulePullbackFiniteFree
public import Ladic.SliceBaseChange

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [DiscreteTopology K]

/-- The usual local finite-rank condition on the classical étale site. -/
def IsEtaleLisseOfRank (M : SheafOfModules.{u + 1} (etaleCoefficientRing X K)) (r : ℕ) : Prop :=
  ∃ (I : Type (u + 1)) (U : I → X.Etale), (smallEtaleTopology X).CoversTop U ∧
    ∀ i, Nonempty (M.over (U i) ≅ finiteFree ((etaleCoefficientRing X K).over (U i)) r)

instance etaleModuleOverPushforward_isRightAdjoint (U : X.Etale) :
    (SheafOfModules.pushforward.{u + 1}
      (coefficientOver (etaleCoefficientMap X K) U)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u + 1}
      (coefficientOver (etaleCoefficientMap X K) U).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{0, u + 1, u, u + 1, u} _
  infer_instance

noncomputable def etaleModulePullbackOver (U : X.Etale) :
    SheafOfModules.{u + 1} ((etaleCoefficientRing X K).over U) ⥤
      SheafOfModules.{u + 1} ((coefficientRing X K).over ((etaleToProetale X).obj U)) :=
  SheafOfModules.pullback (coefficientOver (etaleCoefficientMap X K) U)

/-- Inverse image commutes with restriction to each étale covering object. -/
noncomputable def etaleModulePullbackRestrictionIso (U : X.Etale) :
    etaleModulePullback X K ⋙
      SheafOfModules.overFunctor (coefficientRing X K) ((etaleToProetale X).obj U) ≅
    SheafOfModules.overFunctor (etaleCoefficientRing X K) U ⋙ etaleModulePullbackOver X K U :=
  pullbackRestrictionIso (etaleCoefficientMap X K) U

noncomputable def etaleModulePullbackFiniteFreeIso (r : ℕ) :
    (etaleModulePullback X K).obj (finiteFree (etaleCoefficientRing X K) r) ≅
      finiteFree (coefficientRing X K) r :=
  modulePullbackFiniteFreeIso (etaleCoefficientMap X K) r

/-- A specified classical local trivialization gives a pro-étale one. -/
noncomputable def etaleModulePullbackLocalFreeIso
    (M : SheafOfModules.{u + 1} (etaleCoefficientRing X K)) (U : X.Etale) (r : ℕ)
    (e : M.over U ≅ finiteFree ((etaleCoefficientRing X K).over U) r) :
    ((etaleModulePullback X K).obj M).over ((etaleToProetale X).obj U) ≅
      finiteFree ((coefficientRing X K).over ((etaleToProetale X).obj U)) r :=
  (etaleModulePullbackRestrictionIso X K U).app M ≪≫
    (etaleModulePullbackOver X K U).mapIso e ≪≫
      modulePullbackFiniteFreeIso (coefficientOver (etaleCoefficientMap X K) U) r

/-- Inverse image of every classical lisse sheaf preserves its finite rank.
This is the forward direction of Bhatt–Scholze, Corollary 5.1.5. -/
theorem etaleModulePullback_isLisseOfRank
    (M : SheafOfModules.{u + 1} (etaleCoefficientRing X K)) (r : ℕ)
    (hM : IsEtaleLisseOfRank X K M r) :
    IsLisseOfRank ((etaleModulePullback X K).obj M) r := by
  obtain ⟨I, U, hU, ht⟩ := hM
  refine ⟨I, fun i => (etaleToProetale X).obj (U i),
    coversTop_baseChange (etaleToProetale X) hU, fun i => ?_⟩
  obtain ⟨e⟩ := ht i
  exact ⟨etaleModulePullbackLocalFreeIso X K M (U i) r e⟩

end Ladic
