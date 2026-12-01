/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterPullbackLocal
public import Ladic.PullbackLocalLine
public import Ladic.ModuleLocalIso

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y : Scheme.{u}} (f : X ⟶ Y) {K : Type u}
  [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {G : Type*} [Group G] [Finite G] {U : Y.ProEt}
  (a : G →* Aut U) (χ : G →* Kˣ)
  [IsIso (proetaleDeckMap a)]
  [IsIso (proetaleDeckMap ((Functor.mapAut U (proetaleBaseChange f)).comp a))]

/-- The canonical character comparison is invertible on the base-changed torsor. -/
theorem characterPullbackComparison_over_isIso :
    IsIso ((characterPullbackComparison f a χ).over ((proetaleBaseChange f).obj U)) := by
  letI : (SheafOfModules.pushforward.{u + 1}
      (coefficientBaseChange f (ULift.{u + 1} K))).IsRightAdjoint :=
    largeCoefficientPushforward_isRightAdjoint K f
  apply pullback_localLine_isIso (coefficientBaseChange f (ULift.{u + 1} K)) U
    (liftCoefficientModule (characterSheaf a χ))
    (liftCoefficientModule (characterSheaf ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ))
    (characterPullbackComparison f a χ)
    (liftCoefficientModuleLocalLineIso _ _ (characterTrivialization a χ))
    (liftCoefficientModuleLocalLineIso _ _
      (characterTrivialization ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ))
  change (pullbackLiftedCoefficientModuleHomEquiv K f _ _
      (characterPullbackComparison f a χ)).over U ≫ _ = _
  rw [characterPullbackComparison_adjunct]
  exact characterBaseChangeUnit_lift_local f a χ

/-- The canonical comparison identifies inverse image with the character
sheaf of the base-changed finite torsor. -/
theorem characterPullbackComparison_isIso
    (hU : (ProEt.topology Y).CoversTop (fun _ : Unit => U)) :
    IsIso (characterPullbackComparison f a χ) := by
  apply module_isIso_of_coversTop (coversTop_baseChange (proetaleBaseChange f) hU)
  intro i
  exact characterPullbackComparison_over_isIso f a χ

noncomputable def characterPullbackIso
    (hU : (ProEt.topology Y).CoversTop (fun _ : Unit => U)) :
    pullbackLiftedCoefficientModule K f (characterSheaf a χ) ≅
      liftCoefficientModule (characterSheaf ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ) := by
  letI := characterPullbackComparison_isIso f a χ hU
  exact asIso (characterPullbackComparison f a χ)
end Ladic
