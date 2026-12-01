/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Endomorphism

/-! Transport scheme automorphisms and fixed boundary inclusions through
a specified isomorphism. All equalities retain their maps. -/

@[expose] public section
namespace Ladic
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {X Y Z B : C}

theorem transportedAut_over (e : X ≅ Y) (a : Aut Y) (g : Y ⟶ B)
    (h : a.hom ≫ g = g) :
    (e ≪≫ a ≪≫ e.symm).hom ≫ (e.hom ≫ g) = e.hom ≫ g := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, h]

theorem transportedAut_fixed (e : X ≅ Y) (a : Aut Y) (i : Z ⟶ Y)
    (h : i ≫ a.hom = i) :
    (i ≫ e.inv) ≫ (e ≪≫ a ≪≫ e.symm).hom = i ≫ e.inv := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h]

end Ladic
