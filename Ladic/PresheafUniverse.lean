/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.CategoryTheory.Category.ULift

@[expose] public section

/-! Universe-safe transport of module presheaves to an equivalent small category. -/
open CategoryTheory
universe u v w z u₁ v₁ u₂ v₂
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{w})

noncomputable def modulePresheafAsSmall :
    PresheafOfModules.{z} R ≌
      PresheafOfModules.{z} ((AsSmall.down : AsSmall.{w} C ⥤ C).op ⋙ R) where
  functor := PresheafOfModules.pushforward (F := AsSmall.down) (𝟙 _)
  inverse := PresheafOfModules.pushforward (F := AsSmall.up) (𝟙 R)
  unitIso := NatIso.ofComponents
    (fun M => PresheafOfModules.isoMk (fun X => Iso.refl _) (by intros; ext x; rfl))
    (by intros; ext X x; rfl)
  counitIso := NatIso.ofComponents
    (fun M => PresheafOfModules.isoMk (fun X => Iso.refl _) (by intros; ext x; rfl))
    (by intros; ext X x; rfl)
  functor_unitIso_comp M := by ext X x; rfl

/-- Presheaf inverse image exists once module and coefficient universes
contain the objects and morphisms of both indexing categories. -/
theorem modulePresheafPushforward_isRightAdjoint
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D}
    {R : Dᵒᵖ ⥤ RingCat.{max u₁ v₁ u₂ v₂ w}}
    {S : Cᵒᵖ ⥤ RingCat.{max u₁ v₁ u₂ v₂ w}}
    (φ : S ⟶ F.op ⋙ R) :
    (PresheafOfModules.pushforward.{max u₁ v₁ u₂ v₂ w} φ).IsRightAdjoint := by
  let eC := modulePresheafAsSmall.{u₁, v₁, max u₁ v₁ u₂ v₂ w, max u₁ v₁ u₂ v₂ w} S
  let eD := modulePresheafAsSmall.{u₂, v₂, max u₁ v₁ u₂ v₂ w, max u₁ v₁ u₂ v₂ w} R
  let F' : AsSmall.{max u₁ v₁ u₂ v₂ w} C ⥤ AsSmall.{max u₁ v₁ u₂ v₂ w} D :=
    AsSmall.down ⋙ F ⋙ AsSmall.up
  let φ' : (AsSmall.down : AsSmall.{max u₁ v₁ u₂ v₂ w} C ⥤ C).op ⋙ S ⟶
      F'.op ⋙ (AsSmall.down : AsSmall.{max u₁ v₁ u₂ v₂ w} D ⥤ D).op ⋙ R :=
    Functor.whiskerLeft AsSmall.down.op φ
  haveI : (PresheafOfModules.pushforward.{max u₁ v₁ u₂ v₂ w} φ').IsRightAdjoint :=
    inferInstance
  exact Functor.isRightAdjoint_of_iso (show
    eD.functor ⋙ PresheafOfModules.pushforward.{max u₁ v₁ u₂ v₂ w} φ' ⋙ eC.inverse ≅
      PresheafOfModules.pushforward.{max u₁ v₁ u₂ v₂ w} φ from
    NatIso.ofComponents
      (fun M => PresheafOfModules.isoMk (fun X => Iso.refl _) (by intros; ext x; rfl))
      (by intros; ext X x; rfl))

end Ladic
