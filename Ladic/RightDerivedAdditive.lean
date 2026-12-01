/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Abelian.RightDerived

@[expose] public section

/-! Additivity of injective resolutions up to homotopy and of higher derived functors. -/
open CategoryTheory Limits
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable (C : Type u) [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]

instance injectiveResolutions_additive : (injectiveResolutions C).Additive where
  map_add {X Y} f g := by
    change (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (f + g) _ _) =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc f _ _) +
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc g _ _)
    rw [← Functor.map_add]
    apply HomotopyCategory.eq_of_homotopy
    apply InjectiveResolution.descHomotopy (f + g)
    · simp
    · simp [Preadditive.comp_add, Preadditive.add_comp]

variable {C} {D : Type*} [Category* D] [Abelian D]

instance rightDerived_additive (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (F.rightDerived n).Additive := by
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
  infer_instance
end Ladic
