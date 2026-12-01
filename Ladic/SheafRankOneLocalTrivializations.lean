/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! Local rank-one trivializations give Mathlib's locally free sheaf
predicate, retaining the singleton index of every local basis. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w t
namespace Ladic
set_option backward.isDefEq.respectTransparency false

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The rank-one free sheaf is the structural module. -/
def sheafFreePUnitIsoUnit
    {D : Type*} [Category* D] {K : GrothendieckTopology D}
    (S : Sheaf K RingCat.{u}) [HasWeakSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    SheafOfModules.free (R := S) PUnit.{u + 1} ≅ SheafOfModules.unit S :=
  coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit S)

/-- Rank-one local basis data on the given covering objects. -/
def rankOneLocalGeneratorsOfTrivializations (M : SheafOfModules.{u} R)
    {I : Type t} (U : I → C) (hU : J.CoversTop U)
    (e : ∀ i, M.over (U i) ≅ SheafOfModules.unit (R.over (U i))) :
    M.LocalGeneratorsData where
  I := I
  X := U
  coversTop := hU
  generators i :=
    (SheafOfModules.free.generatingSections (R := R.over (U i)) PUnit.{u + 1}).ofEpi
      ((sheafFreePUnitIsoUnit (R.over (U i))).hom ≫ (e i).inv)

theorem rankOneLocalGeneratorsOfTrivializations_isLocallyFreeData
    (M : SheafOfModules.{u} R) {I : Type t} (U : I → C) (hU : J.CoversTop U)
    (e : ∀ i, M.over (U i) ≅ SheafOfModules.unit (R.over (U i))) :
    (rankOneLocalGeneratorsOfTrivializations M U hU e).IsLocallyFreeData where
  isIso i := by
    change IsIso
      (((SheafOfModules.free.generatingSections (R := R.over (U i)) PUnit.{u + 1}).ofEpi
        ((sheafFreePUnitIsoUnit (R.over (U i))).hom ≫ (e i).inv)).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π]
    infer_instance

theorem rankOneLocalGeneratorsOfTrivializations_basis
    (M : SheafOfModules.{u} R) {I : Type t} (U : I → C) (hU : J.CoversTop U)
    (e : ∀ i, M.over (U i) ≅ SheafOfModules.unit (R.over (U i))) (i : I) :
    ((rankOneLocalGeneratorsOfTrivializations M U hU e).generators i).I = PUnit.{u + 1} :=
  rfl

/-- Rank-one local isomorphisms imply the locally free predicate. -/
theorem sheaf_isLocallyFree_of_rankOne_trivializations
    (M : SheafOfModules.{u} R) {I : Type t} (U : I → C) (hU : J.CoversTop U)
    (e : ∀ i, M.over (U i) ≅ SheafOfModules.unit (R.over (U i))) : M.IsLocallyFree := by
  let q := rankOneLocalGeneratorsOfTrivializations M U hU e
  haveI : q.IsLocallyFreeData :=
    rankOneLocalGeneratorsOfTrivializations_isLocallyFreeData M U hU e
  exact q.isLocallyFree

end Ladic
