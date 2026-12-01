/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Limits.HasLimits

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe v u v' u'
namespace Ladic

/-- Unique lifting against a fixed map passes from the objects of any diagram
to its colimit. This is a consequence of the colimit universal property. -/
theorem colimit_postcomp_bijective {C : Type u} [Category.{v} C]
    {J : Type u'} [Category.{v'} J] (F : J ⥤ C) [HasColimit F]
    {X Y : C} (p : X ⟶ Y)
    (h : ∀ j, Function.Bijective (fun f : F.obj j ⟶ X => f ≫ p)) :
    Function.Bijective (fun f : colimit F ⟶ X => f ≫ p) := by
  constructor
  · intro f g hfg
    apply colimit.hom_ext
    intro j
    apply (h j).injective
    simpa only [Category.assoc] using congrArg (colimit.ι F j ≫ ·) hfg
  · intro f
    choose g hg using fun j => (h j).surjective (colimit.ι F j ≫ f)
    let c : Cocone F :=
      { pt := X
        ι :=
          { app := g
            naturality := by
              intro i j a
              have hh : F.map a ≫ g j = g i := by
                apply (h i).injective
                calc
                  (F.map a ≫ g j) ≫ p = F.map a ≫ colimit.ι F j ≫ f :=
                    (Category.assoc _ _ _).trans (congrArg (F.map a ≫ ·) (hg j))
                  _ = colimit.ι F i ≫ f := by rw [← Category.assoc, colimit.w F a]
                  _ = g i ≫ p := (hg i).symm
              exact hh.trans (Category.comp_id _).symm } }
    refine ⟨colimit.desc F c, ?_⟩
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc, colimit.ι_desc c j]
    exact hg j

end Ladic
