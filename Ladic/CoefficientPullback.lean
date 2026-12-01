/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleBaseChange
public import Ladic.PresheafUniverse
public import Ladic.CoefficientLift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section

/-! Inverse image on module sheaves with universe-lifted continuous coefficients. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
variable (X : Scheme.{u}) (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- The same topological coefficient ring, lifted to the universe needed
for arbitrary sheafification and inverse image on the pro-étale site. -/
noncomputable abbrev largeCoefficientRing := coefficientRing X (ULift.{u + 1} K)

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

noncomputable def largeCoefficientPushforward :
    SheafOfModules.{u + 1} (largeCoefficientRing X K) ⥤
      SheafOfModules.{u + 1} (largeCoefficientRing Y K) :=
  SheafOfModules.pushforward (coefficientBaseChange f (ULift.{u + 1} K))

instance largeCoefficientPushforward_isRightAdjoint :
    (largeCoefficientPushforward K f).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u + 1}
      (coefficientBaseChange f (ULift.{u + 1} K)).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{0, u + 1, u, u + 1, u} _
  exact inferInstanceAs (SheafOfModules.pushforward.{u + 1}
    (coefficientBaseChange f (ULift.{u + 1} K))).IsRightAdjoint

/-- The inverse-image functor, with existence proved. -/
noncomputable def largeCoefficientPullback :
    SheafOfModules.{u + 1} (largeCoefficientRing Y K) ⥤
      SheafOfModules.{u + 1} (largeCoefficientRing X K) :=
  (largeCoefficientPushforward K f).leftAdjoint

noncomputable def largeCoefficientPullbackAdjunction :
    largeCoefficientPullback K f ⊣ largeCoefficientPushforward K f :=
  Adjunction.ofIsRightAdjoint _

/-- Inverse image carries the coefficient line to the coefficient line. -/
noncomputable def largeCoefficientPullbackUnitIso :
    (largeCoefficientPullback K f).obj (SheafOfModules.unit (largeCoefficientRing Y K)) ≅
      SheafOfModules.unit (largeCoefficientRing X K) := by
  letI : (SheafOfModules.pushforward.{u + 1}
      (coefficientBaseChange f (ULift.{u + 1} K))).IsRightAdjoint :=
    largeCoefficientPushforward_isRightAdjoint K f
  haveI : (proetaleBaseChange f).Final := inferInstance
  haveI := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
    (coefficientBaseChange f (ULift.{u + 1} K))
  let e := asIso (SheafOfModules.pullbackObjUnitToUnit (coefficientBaseChange f (ULift.{u + 1} K)))
  exact e

/-- Inverse image of a module in the original coefficient universe. -/
noncomputable def pullbackLiftedCoefficientModule
    (M : SheafOfModules.{u} (coefficientRing Y K)) :
    SheafOfModules.{u + 1} (largeCoefficientRing X K) :=
  (largeCoefficientPullback K f).obj (liftCoefficientModule M)

/-- The universal property applies to the original sheaves after the fully
faithful coefficient-universe enlargement. -/
noncomputable def pullbackLiftedCoefficientModuleHomEquiv
    (M : SheafOfModules.{u} (coefficientRing Y K))
    (N : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    (pullbackLiftedCoefficientModule K f M ⟶ N) ≃
      (liftCoefficientModule M ⟶ (largeCoefficientPushforward K f).obj N) :=
  (largeCoefficientPullbackAdjunction K f).homEquiv _ _
/-- Inverse image of the original coefficient line is the lifted coefficient line. -/
noncomputable def pullbackLiftedCoefficientUnitIso :
    pullbackLiftedCoefficientModule K f (SheafOfModules.unit (coefficientRing Y K)) ≅
      SheafOfModules.unit (largeCoefficientRing X K) :=
  (largeCoefficientPullback K f).mapIso (coefficientModuleLiftUnitIso Y K) ≪≫
    largeCoefficientPullbackUnitIso K f
end Ladic
