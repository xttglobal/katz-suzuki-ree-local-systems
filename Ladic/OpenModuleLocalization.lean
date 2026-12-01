/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenModuleAdjunction
public import Ladic.OpenLocalization

@[expose] public section

/-! # Canonical module extension unit and counit

The unit is compatible with the underlying abelian extension unit. It is
an isomorphism under the stated sheafification and Kan-extension assumptions,
so module extension is fully faithful. The counit is a monomorphism.
These are standard subterminal localization identities; see Stacks 18.19.8
for the underlying abelian identity and 18.19.6 for module compatibility.
-/

open CategoryTheory Limits Opposite
open scoped ZeroObject
universe u v w r
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u} [Category.{v} C] (U : C) (hU : IsSubterminal U)
  (R : Cᵒᵖ ⥤ RingCat.{r})

@[simp]
theorem openExtensionModulePresheafAdjunction_unit_app
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)) :
    (openExtensionModulePresheafAdjunction U hU R).unit.app M =
      (openExtensionModuleRestrictionIso U hU R M).inv := by
  change (openExtensionModuleRestrictionIso U hU R M).inv ≫
    (PresheafOfModules.pushforward₀ (Over.forget U) R).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

instance openExtensionModulePresheafAdjunction_unit_isIso :
    IsIso (openExtensionModulePresheafAdjunction.{u,v,r,w} U hU R).unit := by
  haveI (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)) :
      IsIso ((openExtensionModulePresheafAdjunction U hU R).unit.app M) := by
    rw [openExtensionModulePresheafAdjunction_unit_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

theorem openExtensionModuleRestrictionIso_inv_forget
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)) :
    (PresheafOfModules.toPresheaf _).map (openExtensionModuleRestrictionIso U hU R M).inv =
      (openExtensionRestrictionIso U hU M.presheaf).inv ≫
        Functor.whiskerLeft (Over.forget U).op (openExtensionModulePresheafForgetIso U hU R M).inv := by
  apply NatTrans.ext
  funext V
  change (forget₂ (ModuleCat (R.obj (op V.unop.left))) Ab).map
    (eqToHom (openExtensionModuleObj_over U hU R M V.unop).symm) =
      eqToHom (openExtensionObj_over U hU M.presheaf V.unop).symm ≫
        eqToHom (openExtensionModuleObj_forget U R M (op V.unop.left)).symm
  simp only [eqToHom_map, eqToHom_trans]

section Sheaves
variable {J : GrothendieckTopology C} (S : Sheaf J RingCat.{r})
  [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

theorem openExtensionModuleSheafAdjunction_unit_val
    (M : SheafOfModules.{w} (S.over U)) :
    ((openExtensionModuleSheafAdjunction U hU S).unit.app M).val =
      (openExtensionModulePresheafAdjunction U hU S.obj).unit.app M.val ≫
        (PresheafOfModules.pushforward₀ (Over.forget U) S.obj).map
          ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.app
            (openExtensionModulePresheaf U hU S.obj M.val)) := by
  have hh := (((openExtensionModulePresheafAdjunction U hU S.obj).comp
      (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj))).map_restrictFullyFaithful_unit_app
      (L := openExtensionModuleSheafFunctor U hU S) (R := SheafOfModules.overFunctor S U)
      (SheafOfModules.fullyFaithfulForget (S.over U))
      (Functor.FullyFaithful.id (SheafOfModules.{w} S)) (Iso.refl _) (Iso.refl _) M)
  refine hh.trans ?_
  change ((openExtensionModulePresheafAdjunction U hU S.obj).comp
    (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj))).unit.app M.val ≫
      ((SheafOfModules.forget S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)) ⋙
        PresheafOfModules.pushforward₀ (Over.forget U) S.obj).map (𝟙 _) ≫ 𝟙 _ = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact (Category.comp_id _).trans (Adjunction.comp_unit_app _ _ _)

omit [J.WEqualsLocallyBijective Ab.{w}] in
theorem openExtensionSheafAdjunction_unit_hom (F : Sheaf (J.over U) Ab.{w}) :
    ((openExtensionSheafAdjunction U hU J).unit.app F).hom =
      (openExtensionPresheafAdjunction U hU).unit.app F.obj ≫
        Functor.whiskerLeft (Over.forget U).op
          (CategoryTheory.toSheafify J (openExtensionPresheaf U hU F.obj)) := by
  have hh := (((openExtensionPresheafAdjunction U hU).comp
      (sheafificationAdjunction J Ab.{w})).map_restrictFullyFaithful_unit_app
      (L := openExtensionSheafFunctor U hU J) (R := J.overPullback Ab.{w} U)
      (fullyFaithfulSheafToPresheaf (J.over U) Ab.{w})
      (Functor.FullyFaithful.id (Sheaf J Ab.{w})) (Iso.refl _) (Iso.refl _) F)
  refine hh.trans ?_
  change ((openExtensionPresheafAdjunction U hU).comp
    (sheafificationAdjunction J Ab.{w})).unit.app F.obj ≫
      (sheafToPresheaf J Ab.{w} ⋙
        (Functor.whiskeringLeft _ _ _).obj (Over.forget U).op).map (𝟙 _) ≫ 𝟙 _ = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact (Category.comp_id _).trans (Adjunction.comp_unit_app _ _ _)

theorem openExtensionModuleSheafAdjunction_unit_forget
    (M : SheafOfModules.{w} (S.over U)) :
    (SheafOfModules.toSheaf (S.over U)).map ((openExtensionModuleSheafAdjunction U hU S).unit.app M) =
      (openExtensionSheafAdjunction U hU J).unit.app ((SheafOfModules.toSheaf (S.over U)).obj M) ≫
        (J.overPullback Ab.{w} U).map ((openExtensionModuleSheafCompForgetIso U hU S).inv.app M) := by
  apply (sheafToPresheaf (J.over U) Ab.{w}).map_injective
  change (PresheafOfModules.toPresheaf _).map
    ((openExtensionModuleSheafAdjunction U hU S).unit.app M).val =
      ((openExtensionSheafAdjunction U hU J).unit.app
        ((SheafOfModules.toSheaf (S.over U)).obj M)).hom ≫
          Functor.whiskerLeft (Over.forget U).op
            ((presheafToSheaf J Ab.{w}).map (openExtensionModulePresheafForgetIso U hU S.obj M.val).inv).hom
  rw [openExtensionModuleSheafAdjunction_unit_val, Functor.map_comp,
    openExtensionModulePresheafAdjunction_unit_app]
  change (PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ S.obj)).map
      (openExtensionModuleRestrictionIso U hU S.obj M.val).inv ≫
    Functor.whiskerLeft (Over.forget U).op
      (CategoryTheory.toSheafify J (openExtensionModulePresheaf U hU S.obj M.val).presheaf) = _
  rw [openExtensionModuleRestrictionIso_inv_forget,
    openExtensionSheafAdjunction_unit_hom, openExtensionPresheafAdjunction_unit_app]
  change ((openExtensionRestrictionIso U hU M.val.presheaf).inv ≫
    Functor.whiskerLeft (Over.forget U).op (openExtensionModulePresheafForgetIso U hU S.obj M.val).inv) ≫
    Functor.whiskerLeft (Over.forget U).op
      (CategoryTheory.toSheafify J (openExtensionModulePresheaf U hU S.obj M.val).presheaf) = _
  simp only [Category.assoc, ← Functor.whiskerLeft_comp]
  exact congrArg (fun α => (openExtensionRestrictionIso U hU M.val.presheaf).inv ≫
    Functor.whiskerLeft (Over.forget U).op α)
      (CategoryTheory.toSheafify_naturality J (openExtensionModulePresheafForgetIso U hU S.obj M.val).inv)

section Unit
variable [HasSheafify (J.over U) Ab.{w}]
  [∀ (F : (Over U)ᵒᵖ ⥤ Ab.{w}), (Over.forget U).op.HasPointwiseRightKanExtension F]

instance openExtensionModuleSheafAdjunction_unit_isIso :
    IsIso (openExtensionModuleSheafAdjunction U hU S).unit := by
  haveI (M : SheafOfModules.{w} (S.over U)) :
      IsIso ((openExtensionModuleSheafAdjunction U hU S).unit.app M) := by
    haveI : IsIso ((SheafOfModules.toSheaf (S.over U)).map
        ((openExtensionModuleSheafAdjunction U hU S).unit.app M)) := by
      rw [openExtensionModuleSheafAdjunction_unit_forget]
      infer_instance
    exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf (S.over U))
  exact NatIso.isIso_of_isIso_app _

noncomputable def openExtensionModuleSheafFunctor_fullyFaithful :
    (openExtensionModuleSheafFunctor U hU S).FullyFaithful :=
  (openExtensionModuleSheafAdjunction U hU S).fullyFaithfulLOfIsIsoUnit

instance openExtensionModuleSheafFunctor_full : (openExtensionModuleSheafFunctor U hU S).Full :=
  (openExtensionModuleSheafFunctor_fullyFaithful U hU S).full

instance openExtensionModuleSheafFunctor_faithful : (openExtensionModuleSheafFunctor U hU S).Faithful :=
  (openExtensionModuleSheafFunctor_fullyFaithful U hU S).faithful

noncomputable def openExtensionModuleSheafRestrictionNatIso :
    openExtensionModuleSheafFunctor U hU S ⋙ SheafOfModules.overFunctor S U ≅ 𝟭 _ :=
  (asIso (openExtensionModuleSheafAdjunction U hU S).unit).symm

end Unit
end Sheaves

@[simp]
theorem openExtensionModulePresheafAdjunction_counit_app (M : PresheafOfModules.{w} R) :
    (openExtensionModulePresheafAdjunction U hU R).counit.app M =
      openExtensionModuleDesc U hU R (𝟙 ((PresheafOfModules.pushforward₀ (Over.forget U) R).obj M)) := rfl

instance openExtensionModulePresheafAdjunction_counit_mono (M : PresheafOfModules.{w} R) :
    Mono ((openExtensionModulePresheafAdjunction U hU R).counit.app M) := by
  apply (PresheafOfModules.toPresheaf R).mono_of_mono_map
  rw [openExtensionModulePresheafAdjunction_counit_app, openExtensionModuleDesc_forget,
    CategoryTheory.Functor.map_id]
  change Mono ((openExtensionModulePresheafForgetIso U hU R
      ((PresheafOfModules.pushforward₀ (Over.forget U) R).obj M)).hom ≫
    (openExtensionPresheafAdjunction U hU).counit.app M.presheaf)
  infer_instance

section SheafCounit
variable {J : GrothendieckTopology C} (S : Sheaf J RingCat.{r})
  [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

theorem openExtensionModuleSheafAdjunction_counit_app (M : SheafOfModules.{w} S) :
    (openExtensionModuleSheafAdjunction U hU S).counit.app M =
      (PresheafOfModules.sheafification (𝟙 S.obj)).map
        ((openExtensionModulePresheafAdjunction U hU S.obj).counit.app M.val) ≫
          (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit.app M := by
  have hh := (((openExtensionModulePresheafAdjunction U hU S.obj).comp
      (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj))).map_restrictFullyFaithful_counit_app
      (L := openExtensionModuleSheafFunctor U hU S) (R := SheafOfModules.overFunctor S U)
      (SheafOfModules.fullyFaithfulForget (S.over U))
      (Functor.FullyFaithful.id (SheafOfModules.{w} S)) (Iso.refl _) (Iso.refl _) M)
  refine hh.trans ?_
  change 𝟙 _ ≫ (PresheafOfModules.sheafification (𝟙 S.obj)).map
      ((openExtensionModulePresheafFunctor U hU S.obj).map
        (𝟙 ((PresheafOfModules.pushforward₀ (Over.forget U) S.obj).obj M.val))) ≫
      (PresheafOfModules.sheafification (𝟙 S.obj)).map
        ((openExtensionModulePresheafAdjunction U hU S.obj).counit.app M.val) ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit.app M = _
  rw [(openExtensionModulePresheafFunctor U hU S.obj).map_id,
    (PresheafOfModules.sheafification (𝟙 S.obj)).map_id, Category.id_comp, Category.id_comp]

instance openExtensionModuleSheafAdjunction_counit_mono (M : SheafOfModules.{w} S) :
    Mono ((openExtensionModuleSheafAdjunction U hU S).counit.app M) := by
  rw [openExtensionModuleSheafAdjunction_counit_app]
  infer_instance

end SheafCounit
end Ladic
