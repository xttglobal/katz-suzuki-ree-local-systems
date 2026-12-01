/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientPullback
public import Mathlib.CategoryTheory.Sites.LocalProperties

@[expose] public section
open CategoryTheory
universe u₁ v₁ u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{v} R}

/-- A module-sheaf map is invertible if its restrictions on a covering family are. -/
theorem module_isIso_of_coversTop {I : Type w} {U : I → C}
    (hU : J.CoversTop U) (g : M ⟶ N) (hg : ∀ i, IsIso (g.over (U i))) : IsIso g := by
  haveI : IsIso ((SheafOfModules.toSheaf R).map g) := by
    apply Sheaf.isIso_of_coversTop hU
    intro i
    letI := hg i
    change IsIso ((SheafOfModules.toSheaf (R.over (U i))).map (g.over (U i)))
    infer_instance
  exact isIso_of_reflects_iso g (SheafOfModules.toSheaf R)
end Ladic
