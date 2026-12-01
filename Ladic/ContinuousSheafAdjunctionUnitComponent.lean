/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Sites.Continuous

/-! A component formula for the sheaf adjunction unit. The canonical
whiskering unit contains unitors; these are categorical identity
compositions, and are not a definitional equality to the raw mapped counit. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u₁ v₁ u₂ v₂ u₃ v₃
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem continuousSheafAdjunction_unit_component
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [F.IsContinuous J K] [G.IsContinuous K J]
    (A : Type u₃) [Category.{v₃} A] (M : Sheaf K A) (V : Dᵒᵖ) :
    (((a.sheafPushforwardContinuous (E := A) J K).unit.app M).hom.app V) =
      M.obj.map (a.counit.app V.unop).op := by
  dsimp only [Adjunction.sheafPushforwardContinuous, Adjunction.whiskerLeft,
    Adjunction.op, Functor.leftUnitor, Functor.associator, Functor.whiskerRight, NatTrans.op]
  simp only [NatTrans.comp_app, Category.comp_id]
  simpa only [Functor.id_obj] using
    (Category.id_comp (M.obj.map (a.counit.app V.unop).op))

end Ladic
