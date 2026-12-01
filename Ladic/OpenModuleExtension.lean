/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.Grp.Zero
public import Ladic.OpenExtension
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

@[expose] public section

/-! # Extension by zero for sheaves of modules

The explicit subterminal extension has module-valued fibers and semilinear
restriction maps. Sheafification produces the module sheaf. Forgetting
coefficients naturally recovers the abelian extension already constructed.
Additivity and preservation of finite limits are proved here.
See Stacks 18.19.2 and 18.19.6 for the standard construction.
-/

open CategoryTheory Limits Opposite
open scoped ZeroObject
universe u v w r
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u} [Category.{v} C] (U : C) (hU : IsSubterminal U)
  (R : Cᵒᵖ ⥤ RingCat.{r})

noncomputable instance zeroAb_module (S : Type*) [Semiring S] :
    Module S (0 : Ab.{w}) := by
  letI : Subsingleton (0 : Ab.{w}) := AddCommGrpCat.subsingleton_of_isZero (isZero_zero _)
  exact {
    smul := fun _ _ => 0
    one_smul := by intros; subsingleton
    mul_smul := by intros; subsingleton
    smul_zero := by intros; subsingleton
    smul_add := by intros; subsingleton
    zero_smul := by intros; subsingleton
    add_smul := by intros; subsingleton }

noncomputable def openExtensionModuleObj
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)) (V : Cᵒᵖ) :
    ModuleCat.{w} (R.obj V) := by
  classical
  exact if h : Nonempty (V.unop ⟶ U) then
    M.obj (op (supportedObject U V.unop h)) else ModuleCat.of (R.obj V) (0 : Ab.{w})

noncomputable def openExtensionModuleMap
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R))
    {V W : Cᵒᵖ} (f : V ⟶ W) :
    openExtensionModuleObj U R M V ⟶
      (ModuleCat.restrictScalars (R.map f).hom).obj (openExtensionModuleObj U R M W) := by
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · have hW : Nonempty (W.unop ⟶ U) := ⟨f.unop ≫ Classical.choice hV⟩
    exact eqToHom (by simp [openExtensionModuleObj, hV]) ≫
      M.map (supportedMap U hU f.unop hW hV).op ≫
        (ModuleCat.restrictScalars (R.map f).hom).map
          (eqToHom (by simp [openExtensionModuleObj, hW]))
  · exact 0

theorem openExtensionModuleObj_forget
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)) (V : Cᵒᵖ) :
    (forget₂ (ModuleCat (R.obj V)) Ab).obj (openExtensionModuleObj U R M V) =
      openExtensionObj U M.presheaf V := by
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · simp [openExtensionModuleObj, openExtensionObj, hV]
    rfl
  · simp [openExtensionModuleObj, openExtensionObj, hV]

theorem openExtensionModuleMap_forget
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R))
    {V W : Cᵒᵖ} (f : V ⟶ W) :
    (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleMap U hU R M f) =
      eqToHom (openExtensionModuleObj_forget U R M V) ≫
        openExtensionMap U hU M.presheaf f ≫
          eqToHom (openExtensionModuleObj_forget U R M W).symm := by
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · have hW : Nonempty (W.unop ⟶ U) := ⟨f.unop ≫ Classical.choice hV⟩
    simp only [openExtensionModuleMap, dif_pos hV, openExtensionMap_of_mem _ _ _ _ hV hW,
      Functor.map_comp, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc]
    simp only [eqToHom_trans]
    rfl
  · have hz : IsZero ((forget₂ (ModuleCat (R.obj V)) Ab).obj
        (openExtensionModuleObj U R M V)) := by
      rw [openExtensionModuleObj_forget]
      simpa [openExtensionObj, hV] using isZero_zero Ab.{w}
    exact hz.eq_of_src _ _

noncomputable def openExtensionModulePresheaf
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)) :
    PresheafOfModules.{w} R where
  obj := openExtensionModuleObj U R M
  map := openExtensionModuleMap U hU R M
  map_id V := by
    apply (forget₂ (ModuleCat (R.obj V)) Ab).map_injective
    change (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleMap U hU R M (𝟙 V)) = 𝟙 _
    rw [openExtensionModuleMap_forget]
    change eqToHom _ ≫ (openExtensionPresheaf U hU M.presheaf).map (𝟙 V) ≫ eqToHom _ = _
    simp
  map_comp {V W Z} f g := by
    apply (forget₂ (ModuleCat (R.obj V)) Ab).map_injective
    change (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleMap U hU R M (f ≫ g)) =
      (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleMap U hU R M f) ≫
        (forget₂ (ModuleCat (R.obj W)) Ab).map (openExtensionModuleMap U hU R M g)
    simp only [openExtensionModuleMap_forget, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    change eqToHom _ ≫ (openExtensionPresheaf U hU M.presheaf).map (f ≫ g) ≫ eqToHom _ =
      eqToHom _ ≫ (openExtensionPresheaf U hU M.presheaf).map f ≫
        (openExtensionPresheaf U hU M.presheaf).map g ≫ eqToHom _
    rw [Functor.map_comp, Category.assoc]

noncomputable def openExtensionModulePresheafForgetIso
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)) :
    (openExtensionModulePresheaf U hU R M).presheaf ≅
      openExtensionPresheaf U hU M.presheaf :=
  NatIso.ofComponents (fun V => eqToIso (openExtensionModuleObj_forget U R M V)) (by
    intro V W f
    change (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleMap U hU R M f) ≫
      eqToHom (openExtensionModuleObj_forget U R M W) =
        eqToHom (openExtensionModuleObj_forget U R M V) ≫ _
    rw [openExtensionModuleMap_forget]
    simp [openExtensionPresheaf])

noncomputable def openExtensionModuleHomApp
    {M N : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)} (α : M ⟶ N) (V : Cᵒᵖ) :
    openExtensionModuleObj U R M V ⟶ openExtensionModuleObj U R N V := by
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · exact eqToHom (by simp [openExtensionModuleObj, hV]) ≫
      α.app (op (supportedObject U V.unop hV)) ≫
        eqToHom (by simp [openExtensionModuleObj, hV])
  · exact 0

theorem openExtensionModuleHomApp_forget
    {M N : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)} (α : M ⟶ N) (V : Cᵒᵖ) :
    (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleHomApp U R α V) =
      eqToHom (openExtensionModuleObj_forget U R M V) ≫
        (openExtensionNatTrans U hU ((PresheafOfModules.toPresheaf _).map α)).app V ≫
          eqToHom (openExtensionModuleObj_forget U R N V).symm := by
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · simp only [openExtensionModuleHomApp, openExtensionNatTrans, dif_pos hV,
      Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl
  · have hz : IsZero ((forget₂ (ModuleCat (R.obj V)) Ab).obj
        (openExtensionModuleObj U R M V)) := by
      rw [openExtensionModuleObj_forget]
      simpa [openExtensionObj, hV] using isZero_zero Ab.{w}
    exact hz.eq_of_src _ _

noncomputable def openExtensionModuleNatTrans
    {M N : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)} (α : M ⟶ N) :
    openExtensionModulePresheaf U hU R M ⟶ openExtensionModulePresheaf U hU R N where
  app := openExtensionModuleHomApp U R α
  naturality {V W} f := by
    apply (forget₂ (ModuleCat (R.obj V)) Ab).map_injective
    change (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleMap U hU R M f) ≫
        (forget₂ (ModuleCat (R.obj W)) Ab).map (openExtensionModuleHomApp U R α W) =
      (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleHomApp U R α V) ≫
        (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleMap U hU R N f)
    simp only [openExtensionModuleMap_forget, openExtensionModuleHomApp_forget U hU,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (fun q => eqToHom _ ≫ q ≫ eqToHom _)
      ((openExtensionNatTrans U hU ((PresheafOfModules.toPresheaf _).map α)).naturality f)

theorem openExtensionModuleNatTrans_forget
    {M N : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)} (α : M ⟶ N) :
    (PresheafOfModules.toPresheaf _).map (openExtensionModuleNatTrans U hU R α) =
      (openExtensionModulePresheafForgetIso U hU R M).hom ≫
        (openExtensionPresheafFunctor U hU).map ((PresheafOfModules.toPresheaf _).map α) ≫
          (openExtensionModulePresheafForgetIso U hU R N).inv := by
  apply NatTrans.ext
  funext V
  exact openExtensionModuleHomApp_forget U hU R α V

noncomputable def openExtensionModulePresheafFunctor :
    PresheafOfModules.{w} ((Over.forget U).op ⋙ R) ⥤ PresheafOfModules.{w} R where
  obj := openExtensionModulePresheaf U hU R
  map := openExtensionModuleNatTrans U hU R
  map_id M := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    rw [openExtensionModuleNatTrans_forget,
      (PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ R)).map_id,
      (PresheafOfModules.toPresheaf R).map_id]
    change (openExtensionModulePresheafForgetIso U hU R M).hom ≫
      (openExtensionPresheafFunctor U hU).map (𝟙 M.presheaf) ≫
        (openExtensionModulePresheafForgetIso U hU R M).inv = 𝟙 _
    rw [(openExtensionPresheafFunctor U hU).map_id]
    exact (congrArg (fun g => (openExtensionModulePresheafForgetIso U hU R M).hom ≫ g)
      (Category.id_comp (openExtensionModulePresheafForgetIso U hU R M).inv)).trans
        (openExtensionModulePresheafForgetIso U hU R M).hom_inv_id
  map_comp α β := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    simp [openExtensionModuleNatTrans_forget]

noncomputable def openExtensionModulePresheafCompForgetIso :
    openExtensionModulePresheafFunctor U hU R ⋙ PresheafOfModules.toPresheaf R ≅
      PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ R) ⋙ openExtensionPresheafFunctor U hU :=
  NatIso.ofComponents (openExtensionModulePresheafForgetIso U hU R) (by
    intro M N α
    change (PresheafOfModules.toPresheaf _).map (openExtensionModuleNatTrans U hU R α) ≫ _ = _
    rw [openExtensionModuleNatTrans_forget]
    simp)

instance openExtensionModulePresheafFunctor_additive :
    (openExtensionModulePresheafFunctor U hU R).Additive where
  map_add {M N} α β := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    change (PresheafOfModules.toPresheaf _).map (openExtensionModuleNatTrans U hU R (α + β)) =
      (PresheafOfModules.toPresheaf _).map
        (openExtensionModuleNatTrans U hU R α + openExtensionModuleNatTrans U hU R β)
    simp only [openExtensionModuleNatTrans_forget, Functor.map_add,
      Preadditive.comp_add, Preadditive.add_comp]

section Sheaves
variable {J : GrothendieckTopology C} (S : Sheaf J RingCat.{r})
  [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

noncomputable def openExtensionModuleSheafFunctor :
    SheafOfModules.{w} (S.over U) ⥤ SheafOfModules.{w} S :=
  SheafOfModules.forget (S.over U) ⋙
    openExtensionModulePresheafFunctor U hU S.obj ⋙
      PresheafOfModules.sheafification (𝟙 S.obj)

noncomputable def openExtensionModuleSheafCompForgetIso :
    openExtensionModuleSheafFunctor U hU S ⋙ SheafOfModules.toSheaf S ≅
      SheafOfModules.toSheaf (S.over U) ⋙ openExtensionSheafFunctor U hU J :=
  Functor.isoWhiskerLeft (SheafOfModules.forget (S.over U))
    (Functor.isoWhiskerRight (openExtensionModulePresheafCompForgetIso U hU S.obj)
      (presheafToSheaf J Ab.{w}))

instance openExtensionModuleSheafFunctor_additive :
    (openExtensionModuleSheafFunctor U hU S).Additive := by
  haveI : (openExtensionModuleSheafFunctor U hU S ⋙ SheafOfModules.toSheaf S).Additive :=
    Functor.additive_of_iso (openExtensionModuleSheafCompForgetIso U hU S).symm
  exact Functor.additive_of_comp_faithful _ (SheafOfModules.toSheaf S)

instance openExtensionModuleSheafFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (openExtensionModuleSheafFunctor U hU S) := by
  haveI : PreservesFiniteLimits
      (SheafOfModules.toSheaf (S.over U) ⋙ openExtensionSheafFunctor U hU J) :=
    comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteLimits
      (openExtensionModuleSheafFunctor U hU S ⋙ SheafOfModules.toSheaf S) :=
    preservesFiniteLimits_of_natIso (openExtensionModuleSheafCompForgetIso U hU S).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (SheafOfModules.toSheaf S)

end Sheaves

end Ladic

