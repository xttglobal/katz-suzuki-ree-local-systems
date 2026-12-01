/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Filtered stage equalizers give an equalizer on any specified colimit
cocones, retaining the arrows between their points. -/
noncomputable def filteredEqualizerCocones
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F₀ F₁ F₂ : J ⥤ Type (u + 1)}
    (α : F₀ ⟶ F₁) (β γ : F₁ ⟶ F₂) (w : α ≫ β = α ≫ γ)
    (h : ∀ j, IsLimit (Fork.ofι (α.app j) (NatTrans.congr_app w j) :
      Fork (β.app j) (γ.app j)))
    (c₀ : Cocone F₀) (c₁ : Cocone F₁) (c₂ : Cocone F₂)
    (h₀ : IsColimit c₀) (h₁ : IsColimit c₁) (h₂ : IsColimit c₂)
    (a : c₀.pt ⟶ c₁.pt) (b g : c₁.pt ⟶ c₂.pt) (v : a ≫ b = a ≫ g)
    (ha : ∀ j, c₀.ι.app j ≫ a = α.app j ≫ c₁.ι.app j)
    (hb : ∀ j, c₁.ι.app j ≫ b = β.app j ≫ c₂.ι.app j)
    (hg : ∀ j, c₁.ι.app j ≫ g = γ.app j ≫ c₂.ι.app j) :
    IsLimit (Fork.ofι a v : Fork b g) := by
  have hk : IsLimit (Fork.ofι α w) := by
    apply evaluationJointlyReflectsLimits
    intro j
    exact (isLimitMapConeForkEquiv ((evaluation J (Type (u + 1))).obj j) w).symm (h j)
  have ht := isLimitForkMapOfIsLimit (colim : (J ⥤ Type (u + 1)) ⥤ Type (u + 1)) w hk
  let e₀ := (colimit.isColimit F₀).coconePointUniqueUpToIso h₀
  let e₁ := (colimit.isColimit F₁).coconePointUniqueUpToIso h₁
  let e₂ := (colimit.isColimit F₂).coconePointUniqueUpToIso h₂
  refine Fork.isLimitOfIsos _ ht _ e₁ e₂ e₀ ?_ ?_ ?_
  · apply colimit.hom_ext
    intro j
    simpa [e₁, e₂] using hb j
  · apply colimit.hom_ext
    intro j
    simpa [e₁, e₂] using hg j
  · apply colimit.hom_ext
    intro j
    simpa [e₀, e₁] using ha j

end Ladic
