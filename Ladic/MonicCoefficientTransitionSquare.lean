/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Functor.Basic

/-! Cancellation of an inclusion turns a commuting square on ambient
coefficients into the square on their subobjects. -/

public section
universe u v u' v'
namespace Ladic
open CategoryTheory
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- The subobject maps are supplied as named morphisms, so this proof
never unfolds their construction by a kernel universal property. -/
theorem monicCoefficientTransitionSquare (F : C ⥤ D)
    {A₀ A₁ A : C} {B₀ B₁ B : D}
    (i₀ : A₀ ⟶ A) (i₁ : A₁ ⟶ A) (j₀ : B₀ ⟶ B) (j₁ : B₁ ⟶ B) [Mono j₀]
    (c : F.obj A ⟶ B) (k₀ : F.obj A₀ ⟶ B₀) (k₁ : F.obj A₁ ⟶ B₁)
    (s : A₁ ⟶ A₀) (t : B₁ ⟶ B₀) (a : A ⟶ A) (b : B ⟶ B)
    (h₀ : k₀ ≫ j₀ = F.map i₀ ≫ c) (h₁ : k₁ ≫ j₁ = F.map i₁ ≫ c)
    (hs : s ≫ i₀ = i₁ ≫ a) (ht : t ≫ j₀ = j₁ ≫ b)
    (hab : F.map a ≫ c = c ≫ b) : F.map s ≫ k₀ = k₁ ≫ t := by
  apply (cancel_mono j₀).mp
  simp only [Category.assoc, h₀, ht]
  rw [← Category.assoc (F.map s), ← F.map_comp, hs, F.map_comp,
    Category.assoc, hab, ← Category.assoc, ← h₁, Category.assoc]

end Ladic
