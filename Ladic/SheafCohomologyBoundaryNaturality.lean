/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafCohomologyExactSequence

/-! The Ext connecting map intertwines any endomorphism of its short
exact coefficient sequence. This is native Yoneda composition and the
short-exact extension-class naturality. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u v w r
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{r} (Sheaf J AddCommGrpCat.{w})]

theorem sheafCohomologyBoundary_end_naturality
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w})) (hS : S.ShortExact)
    (φ : S ⟶ S) (i : ℕ) (x : S.X₃.H i) :
    sheafCohomologyBoundary S hS i (Sheaf.H.map φ.τ₃ i x) =
      Sheaf.H.map φ.τ₁ (i+1) (sheafCohomologyBoundary S hS i x) := by
  change (x.comp (Ext.mk₀ φ.τ₃) (add_zero i)).comp hS.extClass rfl =
    (x.comp hS.extClass rfl).comp (Ext.mk₀ φ.τ₁) (add_zero (i+1))
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    ← hS.extClass_naturality hS φ]

end Ladic
