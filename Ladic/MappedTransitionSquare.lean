/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Functor.Basic

@[expose] public section
open CategoryTheory
namespace Ladic

/-- Compose two commuting squares while keeping the specified comparison
maps abstract. In particular their definitions need not be reduced. -/
theorem mappedTransitionSquare_of_comparison_formulas
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B X Y : C} {S T : D}
    (d : A ⟶ B) (h : X ⟶ Y) (a : A ⟶ X) (b : B ⟶ Y)
    (s : F.obj X ⟶ S) (t : F.obj Y ⟶ T) (p : S ⟶ T)
    (e : F.obj A ⟶ S) (e' : F.obj B ⟶ T)
    (he : e = F.map a ≫ s) (he' : e' = F.map b ≫ t)
    (hc : d ≫ b = a ≫ h) (hs : F.map h ≫ t = s ≫ p) :
    F.map d ≫ e' = e ≫ p := by
  rw [he, he']
  calc
    _ = F.map (d ≫ b) ≫ t := by
      rw [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = F.map (a ≫ h) ≫ t := congrArg (fun k => F.map k ≫ t) hc
    _ = (F.map a ≫ s) ≫ p := by
      rw [CategoryTheory.Functor.map_comp, Category.assoc, hs, Category.assoc]

end Ladic
