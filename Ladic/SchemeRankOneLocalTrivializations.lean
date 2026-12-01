/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafRankOneLocalTrivializations
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Open-restriction trivializations produce rank-one local basis data on
the scheme's ringed-space module site. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  AlgebraicGeometry.Scheme TopologicalSpace
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Convert an open-restriction trivialization to the over-site
trivialization required by Mathlib's locally free sheaf definition. -/
def schemeModuleOverUnitIso {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) :=
  (Scheme.Modules.overEquiv U).unitIso.app (M.over U) ≪≫
    (Scheme.Modules.overEquiv U).inverse.mapIso
      ((Scheme.Modules.overFunctorEquiv U).app M ≪≫ e) ≪≫
    U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf

/-- Local rank-one generators retain exactly the given open cover. -/
def schemeRankOneLocalGenerators {X : Scheme.{u}} (M : X.Modules)
    {I : Type u} (U : I → X.Opens) (hU : IsOpenCover U)
    (e : ∀ i, M.restrict (U i).ι ≅ SheafOfModules.unit (U i).toScheme.ringCatSheaf) :
    M.LocalGeneratorsData :=
  rankOneLocalGeneratorsOfTrivializations M U ((Opens.coversTop_iff (X : Type u) U).mpr hU)
    (fun i => schemeModuleOverUnitIso M (U i) (e i))

theorem schemeRankOneLocalGenerators_isLocallyFreeData {X : Scheme.{u}} (M : X.Modules)
    {I : Type u} (U : I → X.Opens) (hU : IsOpenCover U)
    (e : ∀ i, M.restrict (U i).ι ≅ SheafOfModules.unit (U i).toScheme.ringCatSheaf) :
    (schemeRankOneLocalGenerators M U hU e).IsLocallyFreeData :=
  rankOneLocalGeneratorsOfTrivializations_isLocallyFreeData M U _ _

theorem schemeRankOneLocalGenerators_basis {X : Scheme.{u}} (M : X.Modules)
    {I : Type u} (U : I → X.Opens) (hU : IsOpenCover U)
    (e : ∀ i, M.restrict (U i).ι ≅ SheafOfModules.unit (U i).toScheme.ringCatSheaf) (i : I) :
    ((schemeRankOneLocalGenerators M U hU e).generators i).I = PUnit.{u + 1} := rfl

theorem scheme_isLocallyFree_of_rankOne_trivializations {X : Scheme.{u}} (M : X.Modules)
    {I : Type u} (U : I → X.Opens) (hU : IsOpenCover U)
    (e : ∀ i, M.restrict (U i).ι ≅ SheafOfModules.unit (U i).toScheme.ringCatSheaf) :
    M.IsLocallyFree :=
  sheaf_isLocallyFree_of_rankOne_trivializations M U ((Opens.coversTop_iff (X : Type u) U).mpr hU)
    (fun i => schemeModuleOverUnitIso M (U i) (e i))

end Ladic
