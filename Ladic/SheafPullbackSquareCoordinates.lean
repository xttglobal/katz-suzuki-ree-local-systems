/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Iso

/-! A commuting square can be checked after four specified coordinate isomorphisms. -/
public section
namespace Ladic
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]

theorem square_of_iso_coordinates {A B C₀ D A' B' C' D' : C}
    (eA : A ≅ A') (eB : B ≅ B') (eC : C₀ ≅ C') (eD : D ≅ D')
    (f : A ⟶ B) (g : C₀ ⟶ D) (u₀ : A ⟶ C₀) (v₀ : B ⟶ D)
    (f' : A' ⟶ B') (g' : C' ⟶ D') (u' : A' ⟶ C') (v' : B' ⟶ D')
    (hf : f ≫ eB.hom = eA.hom ≫ f')
    (hg : g ≫ eD.hom = eC.hom ≫ g')
    (hu : u₀ ≫ eC.hom = eA.hom ≫ u')
    (hv : v₀ ≫ eD.hom = eB.hom ≫ v')
    (h : f' ≫ v' = u' ≫ g') : f ≫ v₀ = u₀ ≫ g := by
  apply (cancel_mono eD.hom).1
  have h₁ : (f ≫ v₀) ≫ eD.hom = eA.hom ≫ f' ≫ v' := by
    rw [Category.assoc, hv, ← Category.assoc, hf, Category.assoc]
  have h₂ : (u₀ ≫ g) ≫ eD.hom = eA.hom ≫ u' ≫ g' := by
    rw [Category.assoc, hg, ← Category.assoc, hu, Category.assoc]
  exact h₁.trans ((congrArg (fun k => eA.hom ≫ k) h).trans h₂.symm)

end Ladic
