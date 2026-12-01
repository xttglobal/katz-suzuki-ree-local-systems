/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SubterminalModuleSliceCounit
public import Ladic.CoefficientOpenPullback

/-! Geometric coefficient direct image along an open immersion is fully
faithful. The proof retains the slice right adjoint and its comparison
to geometric direct image. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

theorem proetaleOpenObject_subterminal : IsSubterminal (ProEt.mk j) := by
  intro V f g
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono j).mp
  exact f.w.trans g.w.symm

def largeCoefficientOpenPushforwardFullyFaithful :
    (largeCoefficientPushforward K j).FullyFaithful := by
  let U : X.ProEt := ProEt.mk j
  let R := largeCoefficientRing X K
  let a : (SheafOfModules.overFunctor R U :
      SheafOfModules.{u+1} R ⥤ SheafOfModules.{u+1} (R.over U)) ⊣
      (SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) U) :
        SheafOfModules.{u+1} (R.over U) ⥤ SheafOfModules.{u+1} R) :=
    SheafOfModules.overPushforwardOverAdj (R := R) U
  haveI : ∀ M, IsIso (a.counit.app M) := by
    intro M
    exact subterminalModuleSlice_counit_isIso R U
      (proetaleOpenObject_subterminal j) M
  haveI : IsIso a.counit := NatIso.isIso_of_isIso_app _
  let ff := a.fullyFaithfulROfIsIsoCounit
  let e := proetaleSliceModuleEquivalence.{u,u+1,u+1} U (ULift.{u+1} K)
  exact (e.fullyFaithfulInverse.comp ff).ofIso
    (proetaleSliceDirectImageIso U (ULift.{u+1} K))

theorem largeCoefficientOpenPushforward_counit_isIso
    (M : SheafOfModules.{u+1} (largeCoefficientRing Y K)) :
    IsIso ((largeCoefficientPullbackAdjunction K j).counit.app M) := by
  let ff := largeCoefficientOpenPushforwardFullyFaithful K j
  letI : (largeCoefficientPushforward K j).Full := ff.full
  letI : (largeCoefficientPushforward K j).Faithful := ff.faithful
  infer_instance

end Ladic
