/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! Morphisms out of the canonical comparison of left adjoints are
controlled by their right adjoints. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] Adjunction.leftAdjointUniq

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

theorem leftAdjointComparison_hom_comp
    {L₀ L₁ : C ⥤ D} {R₀ R₁ : D ⥤ C}
    (a₀ : L₀ ⊣ R₀) (a₁ : L₁ ⊣ R₁) (e : R₀ ≅ R₁)
    {X : C} {Y : D} (f₀ : L₀.obj X ⟶ Y) (f₁ : L₁.obj X ⟶ Y)
    (h : a₀.homEquiv X Y f₀ ≫ e.hom.app Y = a₁.homEquiv X Y f₁) :
    (Adjunction.leftAdjointUniq (a₀.ofNatIsoRight e) a₁).hom.app X ≫ f₁ = f₀ := by
  apply ((a₀.ofNatIsoRight e).homEquiv X Y).injective
  calc
    _ = (a₀.ofNatIsoRight e).homEquiv X (L₁.obj X)
        ((Adjunction.leftAdjointUniq (a₀.ofNatIsoRight e) a₁).hom.app X) ≫ R₁.map f₁ :=
      (a₀.ofNatIsoRight e).homEquiv_naturality_right _ _
    _ = a₁.unit.app X ≫ R₁.map f₁ :=
      congrArg (fun k => k ≫ R₁.map f₁)
        (Adjunction.homEquiv_leftAdjointUniq_hom_app (a₀.ofNatIsoRight e) a₁ X)
    _ = a₁.homEquiv X Y f₁ := (a₁.homEquiv_unit X Y f₁).symm
    _ = a₀.homEquiv X Y f₀ ≫ e.hom.app Y := h.symm
    _ = _ := (Adjunction.homEquiv_ofNatIsoRight_apply a₀ e f₀).symm

theorem compositeAdjunction_transpose
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    {X : C} {Y : D} {Z : E} (f : L₁.obj X ⟶ Y) (g : L₂.obj Y ⟶ Z) :
    (a₁.comp a₂).homEquiv X Z (L₂.map f ≫ g) =
      a₁.homEquiv X Y f ≫ R₁.map (a₂.homEquiv Y Z g) := by
  rw [Adjunction.comp_homEquiv]
  change a₁.homEquiv X (R₂.obj Z) (a₂.homEquiv (L₁.obj X) Z (L₂.map f ≫ g)) = _
  rw [a₂.homEquiv_naturality_left, a₁.homEquiv_naturality_right]

end Ladic
