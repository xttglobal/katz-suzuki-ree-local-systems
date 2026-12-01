/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiModuleCoefficients
public import Ladic.ModuleCoefficientEquivalence
public import Ladic.PresheafUniverse
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

/-! The ringed-site inverse image from Zariski modules to structural
pro-etale modules. Its sheaf condition comes from module sheafification,
and its right adjoint is the previously constructed restriction. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})

/-- The inverse coefficient identification uses the open-section
isomorphism, after removing the artificial universe lift. -/
def proetaleZariskiLiftedCoefficientMap :
    ModuleCoefficientMap (frameCoefficientRing (proetaleZariskiStructureRing X)).obj
      X.ringCatSheaf.obj where
  app U := (Scheme.Opens.topIso (X := X) U.unop).hom.hom.comp
    (ULift.ringEquiv :
      ULift.{u+1} Γ(Scheme.Opens.toScheme (X := X) U.unop, ⊤) ≃+*
        Γ(Scheme.Opens.toScheme (X := X) U.unop, ⊤)).toRingHom
  naturality {U V} f a :=
    (geometricOpenRingIso_naturality f.unop.le a.down).symm

/-- O_X and the restricted large structure ring give equivalent module
categories, even though their coefficient universes differ. -/
def proetaleZariskiCoefficientEquivalence :
    SheafOfModules.{u+1} X.ringCatSheaf ≌
      SheafOfModules.{u+1} (frameCoefficientRing (proetaleZariskiStructureRing X)) :=
  moduleCoefficientEquivalence (proetaleZariskiNativeCoefficientMap X)
    (proetaleZariskiLiftedCoefficientMap X)
    (fun U r => ConcreteCategory.congr_hom
      (Scheme.Opens.topIso (X := X) U.unop).inv_hom_id r)
    (by
      intro U r
      apply ULift.ext
      exact ConcreteCategory.congr_hom
        (Scheme.Opens.topIso (X := X) U.unop).hom_inv_id r.down)

/-- The ringed-site map to the restricted large structural ring. -/
def proetaleZariskiRingMap :
    frameCoefficientRing (proetaleZariskiStructureRing X) ⟶
      ((opensToProetale X).sheafPushforwardContinuous RingCat.{u+1}
        (Opens.grothendieckTopology X) (ProEt.topology X)).obj
          (frameCoefficientRing (largeProetaleStructureRing X)) := 𝟙 _

/-- Existence is discharged using the proved universe-safe module
presheaf adjoint and pro-etale module sheafification. -/
instance proetaleZariskiModulePushforward_isRightAdjoint :
    (SheafOfModules.pushforward.{u+1} (F := opensToProetale X)
      (proetaleZariskiRingMap X)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u+1} (F := opensToProetale X)
      (proetaleZariskiRingMap X).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{0,u,u,u+1,u} _
  infer_instance

/-- Structural inverse image from Zariski coefficients. -/
def proetaleNativeModulePullback :
    SheafOfModules.{u+1} X.ringCatSheaf ⥤
      SheafOfModules.{u+1} (frameCoefficientRing (largeProetaleStructureRing X)) :=
  (proetaleZariskiCoefficientEquivalence X).functor ⋙
    SheafOfModules.pullback.{u+1} (F := opensToProetale X) (proetaleZariskiRingMap X)

/-- This is adjoint to the native-coefficient Zariski restriction, not to
a replacement functor with stipulated restriction maps. -/
def proetaleNativeModuleAdjunction :
    proetaleNativeModulePullback X ⊣ proetaleZariskiNativeModuleRestriction X :=
  (proetaleZariskiCoefficientEquivalence X).toAdjunction.comp
    (SheafOfModules.pullbackPushforwardAdjunction (F := opensToProetale X)
      (proetaleZariskiRingMap X))

end Ladic
