/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenModuleExtension
public import Ladic.ProetaleSliceEquivalence
public import Ladic.ProetaleOpenExtension
public import Ladic.CoefficientPullback

@[expose] public section

/-! # Open extension with continuous coefficients

Specialization to open immersions and universe-lifted continuous
coefficient rings. The forgetful comparison identifies the underlying
abelian sheaf functor with pro-etale extension by zero.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped ZeroObject
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (j : Y ⟶ X) [IsOpenImmersion j]

noncomputable def largeCoefficientOpenExtension :
    SheafOfModules.{u + 1} (largeCoefficientRing Y K) ⥤
      SheafOfModules.{u + 1} (largeCoefficientRing X K) :=
  (proetaleSliceModuleEquivalence.{u,u + 1,u + 1} (ProEt.mk j) (ULift.{u + 1} K)).inverse ⋙
    openExtensionModuleSheafFunctor.{u + 1,u,u + 1,u + 1} (ProEt.mk j) (proetaleOpen_isSubterminal j)
      (largeCoefficientRing X K)

noncomputable def largeCoefficientOpenExtensionCompForgetIso :
    largeCoefficientOpenExtension K j ⋙ SheafOfModules.toSheaf (largeCoefficientRing X K) ≅
      SheafOfModules.toSheaf (largeCoefficientRing Y K) ⋙ proetaleOpenExtension j :=
  Functor.isoWhiskerLeft
    (proetaleSliceModuleEquivalence.{u,u + 1,u + 1} (ProEt.mk j) (ULift.{u + 1} K)).inverse
    (openExtensionModuleSheafCompForgetIso.{u + 1,u,u + 1,u + 1} (ProEt.mk j) (proetaleOpen_isSubterminal j)
      (largeCoefficientRing X K))

instance largeCoefficientOpenExtension_additive : (largeCoefficientOpenExtension K j).Additive := by
  haveI : (largeCoefficientOpenExtension K j ⋙
      SheafOfModules.toSheaf (largeCoefficientRing X K)).Additive :=
    Functor.additive_of_iso (largeCoefficientOpenExtensionCompForgetIso K j).symm
  exact Functor.additive_of_comp_faithful _ (SheafOfModules.toSheaf (largeCoefficientRing X K))

instance largeCoefficientOpenExtension_preservesFiniteLimits :
    PreservesFiniteLimits (largeCoefficientOpenExtension K j) := by
  haveI : PreservesFiniteLimits
      (SheafOfModules.toSheaf (largeCoefficientRing Y K) ⋙ proetaleOpenExtension j) :=
    comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteLimits (largeCoefficientOpenExtension K j ⋙
      SheafOfModules.toSheaf (largeCoefficientRing X K)) :=
    preservesFiniteLimits_of_natIso (largeCoefficientOpenExtensionCompForgetIso K j).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (SheafOfModules.toSheaf (largeCoefficientRing X K))

end Ladic
