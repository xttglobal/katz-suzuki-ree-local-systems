/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Adjunction.Basic

@[expose] public section
open CategoryTheory
universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Lift an adjunction through faithful forgetful functors when a specified
hom-set equivalence agrees with the underlying adjunction. Naturality is
proved before instantiating any concrete module or sheaf constructions. -/
def adjunctionOfFaithfulHomEquiv
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
    (L : C ⥤ D) (G : D ⥤ C) (P : C ⥤ C') (Q : D ⥤ D') [P.Faithful]
    {L' : C' ⥤ D'} {G' : D' ⥤ C'} (a : L' ⊣ G')
    (eL : L ⋙ Q ≅ P ⋙ L') (eG : G ⋙ P ≅ Q ⋙ G')
    (e : ∀ X Y, (L.obj X ⟶ Y) ≃ (X ⟶ G.obj Y))
    (he : ∀ X Y (f : L.obj X ⟶ Y),
      P.map (e X Y f) ≫ eG.hom.app Y =
        a.homEquiv (P.obj X) (Q.obj Y) (eL.inv.app X ≫ Q.map f)) : L ⊣ G := by
  have hleft {X' X : C} {Y : D} (f : X' ⟶ X) (g : L.obj X ⟶ Y) :
      e X' Y (L.map f ≫ g) = f ≫ e X Y g := by
    apply P.map_injective
    apply (cancel_mono (eG.hom.app Y)).mp
    erw [he, P.map_comp, Category.assoc, he, Q.map_comp, ← Category.assoc]
    have hn : eL.inv.app X' ≫ Q.map (L.map f) =
        L'.map (P.map f) ≫ eL.inv.app X := (eL.inv.naturality f).symm
    erw [hn, Category.assoc, a.homEquiv_naturality_left]
  have hright {X : C} {Y Y' : D} (f : L.obj X ⟶ Y) (g : Y ⟶ Y') :
      e X Y' (f ≫ g) = e X Y f ≫ G.map g := by
    apply P.map_injective
    apply (cancel_mono (eG.hom.app Y')).mp
    erw [he, P.map_comp, Category.assoc]
    have hn : P.map (G.map g) ≫ eG.hom.app Y' =
        eG.hom.app Y ≫ G'.map (Q.map g) := eG.hom.naturality g
    erw [hn, ← Category.assoc, he, Q.map_comp, ← Category.assoc,
      a.homEquiv_naturality_right]
  exact Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        apply (e X' Y).injective
        rw [Equiv.apply_symm_apply, hleft, Equiv.apply_symm_apply]
      homEquiv_naturality_right := hright }

end Ladic
