/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.ProetaleZariskiModule
public import Ladic.GeometricOpenSectionsNaturality
public import Ladic.ModuleSheafCoefficientRestriction

/-! Scheme coefficients on the Zariski restriction. The map Γ(X,U) → ULift
Γ(U,O) is the inverse of the canonical open restriction iso, and its
naturality is proved for the scheme restriction maps. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})

/-- The structural coefficient map from the scheme's ring sheaf to the
restricted large pro-etale structural sheaf. -/
def proetaleZariskiNativeCoefficientMap :
    ModuleCoefficientMap X.ringCatSheaf.obj
      (frameCoefficientRing (proetaleZariskiStructureRing X)).obj where
  app U := (ULift.ringEquiv :
    ULift.{u+1} Γ(Scheme.Opens.toScheme (X := X) U.unop, ⊤) ≃+*
      Γ(Scheme.Opens.toScheme (X := X) U.unop, ⊤)).symm.toRingHom.comp
    (Scheme.Opens.topIso (X := X) U.unop).inv.hom
  naturality {U V} f r :=
    geometricOpenRingIso_inv_ulift_naturality f.unop.le r

/-- Restrict structural modules to Zariski opens with the scheme's
coefficients. Only the coefficient universe changes, not sections. -/
def proetaleZariskiNativeModuleRestriction :
    SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)) ⥤
      SheafOfModules.{v} X.ringCatSheaf :=
  proetaleZariskiModuleRestriction X ⋙
    moduleSheafCoefficientRestriction (proetaleZariskiNativeCoefficientMap X)

theorem proetaleZariskiNativeModuleRestriction_obj
    (M : SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)))
    (U : X.Opens) :
    (((proetaleZariskiNativeModuleRestriction X).obj M).val.obj (op U) : Type v) =
      M.val.obj (op (ProEt.mk U.ι)) := rfl

theorem proetaleZariskiNativeModuleRestriction_map
    (M : SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)))
    {U V : X.Opens} (f : U ⟶ V)
    (x : ((proetaleZariskiNativeModuleRestriction X).obj M).val.obj (op V)) :
    ((proetaleZariskiNativeModuleRestriction X).obj M).val.map f.op x =
      M.val.map ((opensToProetale X).map f).op x := rfl

end Ladic
