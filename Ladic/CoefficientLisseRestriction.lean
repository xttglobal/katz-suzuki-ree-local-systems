/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientModulePullback
public import Ladic.ProetaleSliceDirectImage

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X : Scheme.{u}} (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (U : X.ProEt)

/-- Restriction to the covering scheme through the slice equivalence. -/
noncomputable def coefficientSliceRestriction :
    SheafOfModules.{u + 1} (coefficientRing X K) ⥤
      SheafOfModules.{u + 1} (coefficientRing U.left K) :=
  SheafOfModules.overFunctor (coefficientRing X K) U ⋙
    (proetaleSliceModuleEquivalence.{u, u + 1, u + 1} U K).functor

noncomputable def coefficientSliceRestrictionPushforwardAdjunction :
    coefficientSliceRestriction K U ⊣ coefficientPushforward U.hom K :=
  ((SheafOfModules.overPushforwardOverAdj (R := coefficientRing X K) U).comp
    (proetaleSliceModuleEquivalence.{u, u + 1, u + 1} U K).toAdjunction).ofNatIsoRight
      (proetaleSliceDirectImageIso U K)

noncomputable def coefficientSliceRestrictionIsoPullback :
    coefficientSliceRestriction K U ≅ coefficientModulePullback K U.hom :=
  Adjunction.leftAdjointUniq (coefficientSliceRestrictionPushforwardAdjunction K U)
    (coefficientModulePullbackAdjunction K U.hom)

/-- Restriction to an arbitrary pro-etale site object preserves the
finite-rank lisse condition. No discrete topology assumption is needed. -/
theorem coefficientSliceRestriction_isLisseOfRank
    (M : SheafOfModules.{u + 1} (coefficientRing X K)) (r : ℕ)
    (hM : IsLisseOfRank M r) :
    IsLisseOfRank ((coefficientSliceRestriction K U).obj M) r :=
  isLisseOfRank_of_iso ((coefficientSliceRestrictionIsoPullback K U).symm.app M)
    (coefficientModulePullback_isLisseOfRank K U.hom M r hM)
end Ladic
