/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Sites.Continuous

/-! The map component of continuous direct image is precomposition. This
formula exposes only the map, preserving named adjunction-unit and
product-Iso witnesses for the slice mate proof. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u₁ v₁ u₂ v₂ u₃ v₃
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem continuousSheafPushforward_map_component
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    (A : Type u₃) [Category.{v₃} A]
    {M N : Sheaf K A} (f : M ⟶ N) (V : Cᵒᵖ) :
    (((F.sheafPushforwardContinuous A J K).map f).hom.app V) =
      f.hom.app (F.op.obj V) := rfl

end Ladic
