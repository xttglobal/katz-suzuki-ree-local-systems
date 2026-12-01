/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InvariantSheaf
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

@[expose] public section

open CategoryTheory Limits
universe u v w
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{w}} {G : Type*} [Group G] [Finite G]
  {M : SheafOfModules.{w} R} (ρ : G →* Aut M)

theorem invariantSection_existsUnique (V : Cᵒᵖ) (s : M.val.obj V)
    (hs : ∀ g, ((ρ g).hom.val.app V) s = s) :
    ∃! t, (invariantSheafι ρ).val.app V t = s := by
  let E := SheafOfModules.evaluation R V ⋙ forget (ModuleCat (R.obj.obj V))
  let p := Pi.lift (fun g : G => (ρ g).hom)
  let q := Pi.lift (fun _ : G => 𝟙 M)
  have h : E.map p s = E.map q s := by
    let hp := isLimitOfPreserves E (limit.isLimit (Discrete.functor (fun _ : G => M)))
    apply (Types.isLimitEquivSections hp).injective
    apply Subtype.ext
    funext ⟨g⟩
    change E.map (Pi.π (fun _ : G => M) g) (E.map p s) =
      E.map (Pi.π (fun _ : G => M) g) (E.map q s)
    simp only [← Functor.map_comp_apply, p, q, Pi.lift_π]
    exact hs g
  exact Types.unique_of_type_equalizer _ _
    (isLimitOfHasEqualizerOfPreservesLimit E p q) s h

end Ladic
