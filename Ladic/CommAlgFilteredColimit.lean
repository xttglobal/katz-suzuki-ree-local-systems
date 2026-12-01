/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FlatFilteredColimit
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Filtered.Connected

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

def commAlgToModule : CommAlgCat.{u} R ⥤ ModuleCat.{u} R :=
  forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R)

instance commAlgForget_preservesFilteredColimits :
    PreservesFilteredColimits (forget (CommAlgCat.{u} R)) where
  preserves_filtered_colimits J _ _ := by
    haveI : IsConnected J := IsFiltered.isConnected J
    let G := (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
      Under.forget (CommRingCat.of R) ⋙ forget CommRingCat
    haveI : PreservesColimitsOfShape J G := by
      dsimp [G]
      infer_instance
    exact preservesColimitsOfShape_of_natIso (show G ≅ forget (CommAlgCat R) from Iso.refl _)

instance commAlgToModule_preservesFilteredColimits :
    PreservesFilteredColimits (commAlgToModule R) where
  preserves_filtered_colimits J _ _ := by
    haveI : PreservesColimitsOfShape J (commAlgToModule R ⋙ forget (ModuleCat R)) :=
      preservesColimitsOfShape_of_natIso
        (show forget (CommAlgCat R) ≅ commAlgToModule R ⋙ forget (ModuleCat R) from Iso.refl _)
    exact preservesColimitsOfShape_of_reflects_of_preserves
      (commAlgToModule R) (forget (ModuleCat R))

/-- A filtered colimit of flat commutative algebras is flat over the base ring. -/
theorem commAlg_flat_filtered_colimit {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) [∀ j, Module.Flat R (F.obj j)] :
    Module.Flat R ↑(colimit F) := by
  haveI (j : J) : Module.Flat R ((F ⋙ commAlgToModule R).obj j) := inferInstanceAs
    (Module.Flat R (F.obj j))
  haveI := flat_filtered_colimit R (F ⋙ commAlgToModule R)
  exact Module.Flat.of_linearEquiv
    (preservesColimitIso (commAlgToModule R) F).toLinearEquiv

end Ladic
