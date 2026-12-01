/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Endomorphism

@[expose] public section

namespace Ladic

open CategoryTheory

universe u v w

/-- Inversion turns a contravariant family of automorphisms into a group action. -/
def contravariantAutHom {G : Type w} [Group G] {C : Type u} [Category.{v} C] {X : C}
    (F : G → Aut X) (h1 : (F 1).hom = 𝟙 X)
    (hm : ∀ g h, (F (g * h)).hom = (F g).hom ≫ (F h).hom) : G →* Aut X where
  toFun g := F (g⁻¹)
  map_one' := by
    apply Aut.ext
    change (F ((1 : G)⁻¹)).hom = 𝟙 X
    rw [inv_one]
    exact h1
  map_mul' g h := by
    apply Aut.ext
    change (F ((g * h)⁻¹)).hom = (F (h⁻¹)).hom ≫ (F (g⁻¹)).hom
    rw [mul_inv_rev]
    exact hm _ _

theorem contravariantAutHom_injective {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] {X : C}
    (F : G → Aut X) (h1 : (F 1).hom = 𝟙 X)
    (hm : ∀ g h, (F (g * h)).hom = (F g).hom ≫ (F h).hom)
    (hF : Function.Injective F) : Function.Injective (contravariantAutHom F h1 hm) := by
  intro g h he
  exact inv_injective (hF he)

end Ladic
