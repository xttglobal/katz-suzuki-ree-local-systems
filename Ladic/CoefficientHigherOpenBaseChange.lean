/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientHigherDirectImageCore
public import Ladic.CoefficientOpenInjectives
public import Ladic.CoefficientCartesianOpenBaseChange
public import Ladic.InjectiveResolutionMap
public import Ladic.RightDerivedExactPostcomp

@[expose] public section

/-! Higher direct images commute with open restriction on coefficient sheaves. This
is open localization, not a proper or arbitrary base-change theorem. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
variable {X Y V W : Scheme.{u}}
  (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (g : W ⟶ V) (j' : W ⟶ X) (j : V ⟶ Y) (f : X ⟶ Y)
  [IsOpenImmersion j] [IsOpenImmersion j'] (h : IsPullback g j' j f)

noncomputable def largeCoefficientOpenPullbackPushforwardIso :
    largeCoefficientPushforward K f ⋙ largeCoefficientPullback K j ≅
      largeCoefficientPullback K j' ⋙ largeCoefficientPushforward K g :=
  Functor.isoWhiskerLeft _ (largeCoefficientOpenRestrictionIsoPullback K j).symm ≪≫
    largeCoefficientOpenRestrictionPushforwardIso K g j' j f h ≪≫
    Functor.isoWhiskerRight (largeCoefficientOpenRestrictionIsoPullback K j') _

noncomputable def largeCoefficientHigherOpenBaseChangeIso (n : ℕ) :
    largeCoefficientHigherDirectImage K f n ⋙ largeCoefficientPullback K j ≅
      largeCoefficientPullback K j' ⋙ largeCoefficientHigherDirectImage K g n :=
  (rightDerivedExactPostcompIso (largeCoefficientPushforward K f)
    (largeCoefficientPullback K j) n).symm ≪≫
    rightDerivedNatIso _ (largeCoefficientOpenPullbackPushforwardIso K g j' j f h) n ≪≫
    (exactPrecompRightDerivedIso (largeCoefficientPullback K j')
      (largeCoefficientPushforward K g) n).symm
end Ladic
