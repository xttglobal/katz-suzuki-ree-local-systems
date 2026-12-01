/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

@[expose] public noncomputable section
open CategoryTheory
universe u v w t
namespace Ladic

theorem transitionSquare_comp_right {D : Type u} [Category.{v} D]
    {A B C E G : D} (s : A ⟶ B) (e : A ⟶ C) (f : B ⟶ E)
    (t : C ⟶ E) (i : C ⟶ G) (j : E ⟶ G) (p : G ⟶ G)
    (h : s ≫ f = e ≫ t) (h' : t ≫ j = i ≫ p) :
    s ≫ (f ≫ j) = (e ≫ i) ≫ p := by
  rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc]

theorem sheafCohomology_transitionSquare_apply
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J Ab.{w}] [HasExt.{t} (Sheaf J Ab.{w})]
    {F G P : Sheaf J Ab.{w}} (s : F ⟶ G) (f : F ⟶ P)
    (g : G ⟶ P) (p : P ⟶ P) (h : s ≫ g = f ≫ p)
    (i : ℕ) (x : Sheaf.H.{t, w} F i) :
    Sheaf.H.map.{t, w} g i (Sheaf.H.map.{t, w} s i x) =
      Sheaf.H.map.{t, w} p i (Sheaf.H.map.{t, w} f i x) :=
  (Sheaf.H.map_comp_apply s g x).symm.trans
    ((congrArg (fun a : F ⟶ P => Sheaf.H.map.{t, w} a i x) h).trans
      (Sheaf.H.map_comp_apply f p x))

end Ladic
