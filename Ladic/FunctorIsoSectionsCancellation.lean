/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Iso

/-! Cancellation of a sections isomorphism is performed in the abstract
target category, with every object and morphism already fixed. -/

@[expose] public section
namespace Ladic
open CategoryTheory
variable {C D : Type*} [Category* C] [Category* D]

theorem functorIsoSectionsCancellation (F : C ⥤ D) {A B : C} {Z : D}
    (e : A ≅ B) (k : F.obj B ≅ Z) (t : F.obj A ⟶ F.obj B)
    (h : F.map e.hom ≫ k.hom = t ≫ k.hom) :
    F.map e.inv ≫ t = 𝟙 (F.obj B) := by
  have ht : F.map e.hom = t := (cancel_mono k.hom).mp h
  rw [← ht, ← F.map_comp, e.inv_hom_id, F.map_id]

end Ladic
