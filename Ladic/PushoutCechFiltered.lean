/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PushoutCechComparison
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Čech descent for a filtered-colimit-preserving set-valued functor
passes to filtered colimits of arrows, allowing the base to vary. -/
noncomputable def pushoutCechFork_isLimit_of_filtered
    {C : Type v} [Category.{u} C] [HasPushouts C]
    (Q : C ⥤ Type (u + 1)) [PreservesFilteredColimitsOfSize.{u, u} Q]
    {J : Type u} [SmallCategory J] [IsFiltered J] [HasColimitsOfShape J C]
    {F₀ F₁ : J ⥤ C} (α : F₀ ⟶ F₁)
    (h : ∀ j, IsLimit (pushoutCechFork Q (α.app j))) :
    IsLimit (pushoutCechFork Q (colimMap α)) := by
  let β := pushout.inl α α
  let γ := pushout.inr α α
  let a := Functor.whiskerRight α Q
  let b := Functor.whiskerRight β Q
  let g := Functor.whiskerRight γ Q
  have w : a ≫ b = a ≫ g := by
    apply NatTrans.ext
    funext j
    change Q.map (α.app j) ≫ Q.map (β.app j) = Q.map (α.app j) ≫ Q.map (γ.app j)
    simpa only [← Q.map_comp, NatTrans.comp_app] using
      congrArg Q.map (NatTrans.congr_app (pushout.condition (f := α) (g := α)) j)
  have hk : IsLimit (Fork.ofι a w) := by
    apply evaluationJointlyReflectsLimits
    intro j
    exact (isLimitMapConeForkEquiv ((evaluation J (Type (u + 1))).obj j) w).symm
      ((pushoutCechFork_mapIsLimitEquiv Q ((evaluation J C).obj j) α).symm (h j))
  have ht := isLimitForkMapOfIsLimit (colim : (J ⥤ Type (u + 1)) ⥤ Type (u + 1)) w hk
  let e := preservesColimitNatIso (J := J) Q
  have hc : IsLimit (pushoutCechFork ((colim : (J ⥤ C) ⥤ C) ⋙ Q) α) :=
    Fork.isLimitOfIsos _ ht _ (e.app F₁).symm (e.app (pushout α α)).symm
      (e.app F₀).symm (e.inv.naturality β).symm (e.inv.naturality γ).symm
      (e.inv.naturality α).symm
  exact pushoutCechFork_mapIsLimitEquiv Q (colim : (J ⥤ C) ⥤ C) α hc

/-- The varying-base theorem on specified algebraic colimit points
and a specified compatible arrow, without replacing them by choices. -/
noncomputable def pushoutCechFork_isLimit_of_filtered_cocones
    {C : Type v} [Category.{u} C] [HasPushouts C]
    (Q : C ⥤ Type (u + 1)) [PreservesFilteredColimitsOfSize.{u, u} Q]
    {J : Type u} [SmallCategory J] [IsFiltered J] [HasColimitsOfShape J C]
    {F₀ F₁ : J ⥤ C} (α : F₀ ⟶ F₁)
    (c₀ : Cocone F₀) (c₁ : Cocone F₁) (hc₀ : IsColimit c₀) (hc₁ : IsColimit c₁)
    (f : c₀.pt ⟶ c₁.pt) (hf : ∀ j, c₀.ι.app j ≫ f = α.app j ≫ c₁.ι.app j)
    (h : ∀ j, IsLimit (pushoutCechFork Q (α.app j))) :
    IsLimit (pushoutCechFork Q f) := by
  let e₀ := (colimit.isColimit F₀).coconePointUniqueUpToIso hc₀
  let e₁ := (colimit.isColimit F₁).coconePointUniqueUpToIso hc₁
  have w : e₀.hom ≫ f = colimMap α ≫ e₁.hom := by
    apply colimit.hom_ext
    intro j
    simpa [e₀, e₁] using hf j
  exact pushoutCechFork_isoIsLimitEquiv Q (colimMap α) f e₀ e₁ w
    (pushoutCechFork_isLimit_of_filtered Q α h)

end Ladic
