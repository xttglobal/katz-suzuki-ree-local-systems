/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.Sheafification

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w
namespace Ladic
theorem transitionSquare_transport {D : Type u} [Category.{v} D]
    {A B X Y X' Y' : D} (a : A ⟶ X) (b : B ⟶ Y) (s : A ⟶ B) (t : X ⟶ Y)
    (h : s ≫ b = a ≫ t) (e : X ≅ X') (f : Y ≅ Y') :
    s ≫ (b ≫ f.hom) = (a ≫ e.hom) ≫ (e.inv ≫ t ≫ f.hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (Category.assoc s b f.hom).symm.trans
    ((congrArg (fun g => g ≫ f.hom) h).trans (Category.assoc a t f.hom))

theorem transitionSquare_sheafify
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {D : Type w} [Category D] [HasSheafify J D]
    {A B : Cᵒᵖ ⥤ D} {X Y : Sheaf J D}
    (a : A ⟶ X.obj) (b : B ⟶ Y.obj) (s : A ⟶ B) (t : X ⟶ Y)
    (h : s ≫ b = a ≫ t.hom) :
    (presheafToSheaf J D).map s ≫ ObjectProperty.homMk (sheafifyLift J b Y.property) =
      ObjectProperty.homMk (sheafifyLift J a X.property) ≫ t := by
  apply ObjectProperty.hom_ext
  change sheafifyMap J s ≫ sheafifyLift J b Y.property = sheafifyLift J a X.property ≫ t.hom
  rw [sheafifyMap_sheafifyLift, h, sheafifyLift_comp]


end Ladic
