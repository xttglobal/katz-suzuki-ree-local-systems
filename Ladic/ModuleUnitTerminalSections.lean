/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-! The module unit represents terminal sections. These maps use the
unit-Hom equivalence and restriction maps of the presheaf; evaluation is
inverted by unique maps to the terminal object. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite
universe u v r
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{r}} {T : C} (hT : IsTerminal T)

def moduleTerminalSectionsEquiv (M : SheafOfModules.{r} R) :
    M.sections ≃ M.val.obj (op T) where
  toFun s := s.val (op T)
  invFun z := M.val.sectionsMk
    (fun U => M.val.map (hT.from U.unop).op z) (by
      intro U V f
      rw [← M.val.map_comp_apply]
      have h : (hT.from U.unop).op ≫ f = (hT.from V.unop).op :=
        Quiver.Hom.unop_inj (hT.hom_ext _ _)
      exact M.val.congr_map_apply h z)
  left_inv s := by
    apply PresheafOfModules.sections_ext
    intro U
    exact s.property (hT.from U.unop).op
  right_inv z := by
    have h : hT.from T = 𝟙 T := hT.hom_ext _ _
    change M.val.map (hT.from T).op z = z
    rw [h]
    change M.val.presheaf.map (𝟙 (op T)) z = z
    rw [M.val.presheaf.map_id]
    rfl

def moduleUnitTerminalHomAddEquiv (M : SheafOfModules.{r} R) :
    (SheafOfModules.unit R ⟶ M) ≃+ M.val.obj (op T) where
  toEquiv := M.unitHomEquiv.trans (moduleTerminalSectionsEquiv hT M)
  map_add' f g := rfl

theorem moduleUnitTerminalHomAddEquiv_naturality
    {M N : SheafOfModules.{r} R} (f : SheafOfModules.unit R ⟶ M) (g : M ⟶ N) :
    moduleUnitTerminalHomAddEquiv hT N (f ≫ g) =
      g.val.app (op T) (moduleUnitTerminalHomAddEquiv hT M f) := rfl

end Ladic
