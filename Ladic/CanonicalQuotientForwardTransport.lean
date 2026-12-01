/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Iso

/-! A forward morphism transported through a specified quotient
comparison retains its original projection equation. The equation is
proved, rather than identifying the action by its target alone. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] (F : C ⥤ C)
  {U Q B : C} (e : Q ≅ B) (d : B ⟶ F.obj B)

def canonicalQuotientForwardTransport : Q ⟶ F.obj Q :=
  e.hom ≫ d ≫ F.map e.inv

theorem canonicalQuotientForwardTransport_projection
    (q : U ⟶ Q) (t : U ⟶ B) (v : U ⟶ F.obj U)
    (hq : q ≫ e.hom = t) (ht : t ≫ d = v ≫ F.map t) :
    q ≫ canonicalQuotientForwardTransport F e d = v ≫ F.map q := by
  calc
    q ≫ canonicalQuotientForwardTransport F e d = t ≫ d ≫ F.map e.inv := by
      dsimp only [canonicalQuotientForwardTransport]
      rw [← Category.assoc, ← Category.assoc, hq, Category.assoc]
    _ = (v ≫ F.map t) ≫ F.map e.inv := by rw [← Category.assoc, ht]
    _ = v ≫ F.map q := by
      rw [Category.assoc, ← F.map_comp, ← hq]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Ladic
