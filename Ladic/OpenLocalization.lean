/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenExtension
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

@[expose] public section

/-! # Canonical unit and counit for extension by zero

The canonical unit is an isomorphism, so extension by zero is fully faithful.
The canonical counit on abelian sheaves is a monomorphism. These are the
subterminal-site parts of the standard open-localization formalism;
see Stacks 18.19.8 and Bhatt--Scholze, The pro-etale topology for schemes, 6.1.
-/

open CategoryTheory Limits Opposite
open scoped ZeroObject
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u} [Category.{v} C] (U : C) (hU : IsSubterminal U)

@[simp]
theorem openExtensionPresheafAdjunction_unit_app (F : (Over U)ᵒᵖ ⥤ Ab.{w}) :
    (openExtensionPresheafAdjunction U hU).unit.app F =
      (openExtensionRestrictionIso U hU F).inv := by
  change (openExtensionRestrictionIso U hU F).inv ≫
    Functor.whiskerLeft (Over.forget U).op (𝟙 _) = _
  simp

instance openExtensionPresheafAdjunction_unit_isIso :
    IsIso (openExtensionPresheafAdjunction.{u,v,w} U hU).unit := by
  haveI (F : (Over U)ᵒᵖ ⥤ Ab.{w}) :
      IsIso ((openExtensionPresheafAdjunction U hU).unit.app F) := by
    rw [openExtensionPresheafAdjunction_unit_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

variable (J : GrothendieckTopology C) [HasSheafify J Ab.{w}]
  [HasSheafify (J.over U) Ab.{w}]
  [∀ (F : (Over U)ᵒᵖ ⥤ Ab.{w}),
    (Over.forget U).op.HasPointwiseRightKanExtension F]

noncomputable def openExtensionSheafRestrictionNatIso :
    openExtensionSheafFunctor U hU J ⋙ J.overPullback Ab.{w} U ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft
      (sheafToPresheaf (J.over U) Ab.{w} ⋙ openExtensionPresheafFunctor U hU)
      ((Over.forget U).pushforwardContinuousSheafificationCompatibility
        Ab.{w} (J.over U) J).symm ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf (J.over U) Ab.{w})
      (Functor.isoWhiskerRight (asIso (openExtensionPresheafAdjunction U hU).unit).symm
        (presheafToSheaf (J.over U) Ab.{w})) ≪≫
    asIso (sheafificationAdjunction (J.over U) Ab.{w}).counit

instance openExtensionSheafAdjunction_unit_isIso :
    IsIso (openExtensionSheafAdjunction.{u,v,w} U hU J).unit :=
  (openExtensionSheafAdjunction U hU J).isIso_unit_of_iso
    (openExtensionSheafRestrictionNatIso U hU J)

noncomputable def openExtensionSheafFunctor_fullyFaithful :
    (openExtensionSheafFunctor.{u,v,w} U hU J).FullyFaithful :=
  (openExtensionSheafAdjunction U hU J).fullyFaithfulLOfIsIsoUnit

end Ladic

namespace Ladic
variable {C : Type u} [Category.{v} C] (U : C) (hU : IsSubterminal U)

@[simp]
theorem openExtensionPresheafAdjunction_counit_app (F : Cᵒᵖ ⥤ Ab.{w}) :
    (openExtensionPresheafAdjunction U hU).counit.app F =
      openExtensionDesc U hU (𝟙 ((Over.forget U).op ⋙ F)) := rfl

instance openExtensionDesc_id_app_mono (F : Cᵒᵖ ⥤ Ab.{w}) (V : Cᵒᵖ) :
    Mono ((openExtensionDesc U hU (𝟙 ((Over.forget U).op ⋙ F))).app V) := by
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · simp only [openExtensionDesc, dif_pos hV, NatTrans.id_app, Category.comp_id]
    infer_instance
  · have hz : IsZero ((openExtensionPresheaf U hU ((Over.forget U).op ⋙ F)).obj V) := by
      simpa [openExtensionPresheaf, openExtensionObj, hV] using isZero_zero Ab.{w}
    exact hz.mono _

instance openExtensionPresheafAdjunction_counit_mono (F : Cᵒᵖ ⥤ Ab.{w}) :
    Mono ((openExtensionPresheafAdjunction U hU).counit.app F) := by
  rw [openExtensionPresheafAdjunction_counit_app]
  exact NatTrans.mono_of_mono_app _

variable (J : GrothendieckTopology C) [HasSheafify J Ab.{w}]

@[simp]
theorem openExtensionSheafAdjunction_counit_app (F : Sheaf J Ab.{w}) :
    (openExtensionSheafAdjunction U hU J).counit.app F =
      (presheafToSheaf J Ab.{w}).map
        ((openExtensionPresheafAdjunction U hU).counit.app F.obj) ≫
          (sheafificationAdjunction J Ab.{w}).counit.app F := by
  have h := (((openExtensionPresheafAdjunction U hU).comp
      (sheafificationAdjunction J Ab.{w})).map_restrictFullyFaithful_counit_app
      (L := openExtensionSheafFunctor U hU J) (R := J.overPullback Ab.{w} U)
      (fullyFaithfulSheafToPresheaf (J.over U) Ab.{w})
      (Functor.FullyFaithful.id (Sheaf J Ab.{w})) (Iso.refl _) (Iso.refl _) F)
  refine h.trans ?_
  change 𝟙 _ ≫ (presheafToSheaf J Ab.{w}).map
      ((openExtensionPresheafFunctor U hU).map (𝟙 ((Over.forget U).op ⋙ F.obj))) ≫
      (presheafToSheaf J Ab.{w}).map
        ((openExtensionPresheafAdjunction U hU).counit.app F.obj) ≫
      (sheafificationAdjunction J Ab.{w}).counit.app F = _
  rw [(openExtensionPresheafFunctor U hU).map_id,
    (presheafToSheaf J Ab.{w}).map_id, Category.id_comp, Category.id_comp]

instance openExtensionSheafAdjunction_counit_mono (F : Sheaf J Ab.{w}) :
    Mono ((openExtensionSheafAdjunction U hU J).counit.app F) := by
  rw [openExtensionSheafAdjunction_counit_app]
  infer_instance

end Ladic
