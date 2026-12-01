/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleNativeModulePullback
public import Ladic.ModuleSheafULift

/-! Structural pro-etale realization of scheme modules by ringed-site
inverse image. The construction applies to every module. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Scheme modules have structural pro-etale inverse images. The lift only puts
sections in the universe needed by pro-etale sheafification. -/
def schemeModuleProetaleRealization (X : Scheme.{u}) :
    X.Modules ⥤
      SheafOfModules.{u+1} (frameCoefficientRing (largeProetaleStructureRing X)) :=
  moduleSheafULiftFunctor.{u,u,u+1} X.ringCatSheaf ⋙ proetaleNativeModulePullback X

/-- The precise universal property of this geometric realization. -/
def schemeModuleProetaleRealizationHomEquiv (X : Scheme.{u}) (M : X.Modules)
    (N : SheafOfModules.{u+1} (frameCoefficientRing (largeProetaleStructureRing X))) :
    ((schemeModuleProetaleRealization X).obj M ⟶ N) ≃
      (moduleSheafULift.{u,u,u+1} M ⟶
        (proetaleZariskiNativeModuleRestriction X).obj N) :=
  (proetaleNativeModuleAdjunction X).homEquiv _ _

end Ladic
