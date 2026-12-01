/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FilteredEqualizerCocones

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- If both rows are equalizers and the last two vertical cocones are
filtered colimits, then the first cocone is a colimit as well. -/
noncomputable def filteredEqualizerDescent
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F₀ F₁ F₂ : J ⥤ Type (u + 1)}
    (α : F₀ ⟶ F₁) (β γ : F₁ ⟶ F₂) (w : α ≫ β = α ≫ γ)
    (h : ∀ j, IsLimit (Fork.ofι (α.app j) (NatTrans.congr_app w j) :
      Fork (β.app j) (γ.app j)))
    (c₀ : Cocone F₀) (c₁ : Cocone F₁) (c₂ : Cocone F₂)
    (h₁ : IsColimit c₁) (h₂ : IsColimit c₂)
    (a : c₀.pt ⟶ c₁.pt) (b g : c₁.pt ⟶ c₂.pt) (v : a ≫ b = a ≫ g)
    (ha : ∀ j, c₀.ι.app j ≫ a = α.app j ≫ c₁.ι.app j)
    (hb : ∀ j, c₁.ι.app j ≫ b = β.app j ≫ c₂.ι.app j)
    (hg : ∀ j, c₁.ι.app j ≫ g = γ.app j ≫ c₂.ι.app j)
    (ht : IsLimit (Fork.ofι a v : Fork b g)) : IsColimit c₀ := by
  let d := colimit.desc F₀ c₀
  let a' := d ≫ a
  have v' : a' ≫ b = a' ≫ g := by dsimp [a']; rw [Category.assoc, v, ← Category.assoc]
  have ha' (j : J) : colimit.ι F₀ j ≫ a' = α.app j ≫ c₁.ι.app j := by
    dsimp [a', d]
    rw [colimit.ι_desc_assoc]
    exact ha j
  let hs := filteredEqualizerCocones α β γ w h (colimit.cocone F₀) c₁ c₂
    (colimit.isColimit F₀) h₁ h₂ a' b g v' ha' hb hg
  let e := hs.conePointUniqueUpToIso ht
  have he : d = e.hom := by
    apply Fork.IsLimit.hom_ext ht
    exact (hs.conePointUniqueUpToIso_hom_comp ht WalkingParallelPair.zero).symm
  haveI : IsIso d := he.symm ▸ e.isIso_hom
  haveI : IsIso ((colimit.isColimit F₀).desc c₀) := inferInstanceAs (IsIso d)
  exact (colimit.isColimit F₀).ofPointIso

end Ladic
