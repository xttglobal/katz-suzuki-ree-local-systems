/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenModuleExtension
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

@[expose] public section

/-! # Adjunction and exactness of module extension by zero

The explicit module extension is left adjoint to slice restriction. The
adjunction is first proved on presheaves, using its explicit linear
extension maps, then transported through module sheafification. Together
with the proved finite-limit preservation, it yields exactness on sheaves.
This formalizes the subterminal case of Stacks 18.19.2 and 18.19.3.
-/

open CategoryTheory Limits Opposite
open scoped ZeroObject
universe u v w r
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u} [Category.{v} C] (U : C) (hU : IsSubterminal U)
  (R : Cᵒᵖ ⥤ RingCat.{r})

include hU in
theorem openExtensionModuleObj_over
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)) (V : Over U) :
    openExtensionModuleObj U R M (op V.left) = M.obj (op V) := by
  classical
  simp only [openExtensionModuleObj, dif_pos (show Nonempty (V.left ⟶ U) from ⟨V.hom⟩)]
  have hh : Classical.choice (show Nonempty (V.left ⟶ U) from ⟨V.hom⟩) = V.hom := hU _ _
  dsimp only [supportedObject]
  rw [hh]
  cases V
  rfl

noncomputable def openExtensionModuleRestrictionIso
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)) :
    (PresheafOfModules.pushforward₀ (Over.forget U) R).obj
      (openExtensionModulePresheaf U hU R M) ≅ M :=
  PresheafOfModules.isoMk
    (fun V => eqToIso (openExtensionModuleObj_over U hU R M V.unop)) (by
      intro V W f
      apply (forget₂ (ModuleCat (R.obj (op V.unop.left))) Ab).map_injective
      change (forget₂ (ModuleCat (R.obj (op V.unop.left))) Ab).map
          (openExtensionModuleMap U hU R M f.unop.left.op) ≫
        (forget₂ (ModuleCat (R.obj (op W.unop.left))) Ab).map
          (eqToHom (openExtensionModuleObj_over U hU R M W.unop)) =
        (forget₂ (ModuleCat (R.obj (op V.unop.left))) Ab).map
          (eqToHom (openExtensionModuleObj_over U hU R M V.unop)) ≫ M.presheaf.map f
      rw [openExtensionModuleMap_forget]
      simp only [eqToHom_map, Category.assoc, eqToHom_trans]
      have hn := (openExtensionRestrictionIso U hU M.presheaf).hom.naturality f
      change openExtensionMap U hU M.presheaf f.unop.left.op ≫
        eqToHom (openExtensionObj_over U hU M.presheaf W.unop) =
        eqToHom (openExtensionObj_over U hU M.presheaf V.unop) ≫ M.presheaf.map f at hn
      simpa only [Category.assoc, eqToHom_trans_assoc] using
        congrArg (fun q => eqToHom (openExtensionModuleObj_forget U R M (op V.unop.left)) ≫ q) hn)

noncomputable def openExtensionModuleDescApp
    {M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)} {N : PresheafOfModules.{w} R}
    (β : M ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) R).obj N) (V : Cᵒᵖ) :
    openExtensionModuleObj U R M V ⟶ N.obj V := by
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · exact eqToHom (by simp [openExtensionModuleObj, hV]) ≫
      β.app (op (supportedObject U V.unop hV))
  · exact 0

theorem openExtensionModuleDescApp_forget
    {M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)} {N : PresheafOfModules.{w} R}
    (β : M ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) R).obj N) (V : Cᵒᵖ) :
    (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleDescApp U R β V) =
      eqToHom (openExtensionModuleObj_forget U R M V) ≫
        (openExtensionDesc U hU (F := M.presheaf) (H := N.presheaf)
          ((PresheafOfModules.toPresheaf _).map β)).app V := by
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · simp only [openExtensionModuleDescApp, openExtensionDesc, dif_pos hV,
      Functor.map_comp, eqToHom_map, eqToHom_trans_assoc]
    rfl
  · have hz : IsZero ((forget₂ (ModuleCat (R.obj V)) Ab).obj
        (openExtensionModuleObj U R M V)) := by
      rw [openExtensionModuleObj_forget]
      simpa [openExtensionObj, hV] using isZero_zero Ab.{w}
    exact hz.eq_of_src _ _

noncomputable def openExtensionModuleDesc
    {M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)} {N : PresheafOfModules.{w} R}
    (β : M ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) R).obj N) :
    openExtensionModulePresheaf U hU R M ⟶ N where
  app := openExtensionModuleDescApp U R β
  naturality {V W} f := by
    apply (forget₂ (ModuleCat (R.obj V)) Ab).map_injective
    change (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleMap U hU R M f) ≫
        (forget₂ (ModuleCat (R.obj W)) Ab).map (openExtensionModuleDescApp U R β W) =
      (forget₂ (ModuleCat (R.obj V)) Ab).map (openExtensionModuleDescApp U R β V) ≫
        N.presheaf.map f
    simp only [openExtensionModuleMap_forget, openExtensionModuleDescApp_forget U hU,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (fun q => eqToHom _ ≫ q)
      ((openExtensionDesc U hU (F := M.presheaf) (H := N.presheaf)
          ((PresheafOfModules.toPresheaf _).map β)).naturality f)

theorem openExtensionModuleDesc_forget
    {M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)} {N : PresheafOfModules.{w} R}
    (β : M ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) R).obj N) :
    (PresheafOfModules.toPresheaf _).map (openExtensionModuleDesc U hU R β) =
      (openExtensionModulePresheafForgetIso U hU R M).hom ≫
        openExtensionDesc U hU (F := M.presheaf) (H := N.presheaf)
          ((PresheafOfModules.toPresheaf _).map β) := by
  apply NatTrans.ext
  funext V
  exact openExtensionModuleDescApp_forget U hU R β V

theorem openExtensionModuleRestrict_forget
    {M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)} {N : PresheafOfModules.{w} R}
    (α : openExtensionModulePresheaf U hU R M ⟶ N) :
    (PresheafOfModules.toPresheaf _).map
        ((openExtensionModuleRestrictionIso U hU R M).inv ≫
          (PresheafOfModules.pushforward₀ (Over.forget U) R).map α) =
      openExtensionHomEquiv U hU M.presheaf N.presheaf
        ((openExtensionModulePresheafForgetIso U hU R M).inv ≫
          (PresheafOfModules.toPresheaf _).map α) := by
  apply NatTrans.ext
  funext V
  change (forget₂ (ModuleCat (R.obj (op V.unop.left))) Ab).map
      (eqToHom (openExtensionModuleObj_over U hU R M V.unop).symm) ≫
      (forget₂ (ModuleCat (R.obj (op V.unop.left))) Ab).map (α.app (op V.unop.left)) =
    eqToHom (openExtensionObj_over U hU M.presheaf V.unop).symm ≫
      eqToHom (openExtensionModuleObj_forget U R M (op V.unop.left)).symm ≫
        (forget₂ (ModuleCat (R.obj (op V.unop.left))) Ab).map (α.app (op V.unop.left))
  simp only [eqToHom_map, eqToHom_trans_assoc]

noncomputable def openExtensionModuleHomEquiv
    (M : PresheafOfModules.{w} ((Over.forget U).op ⋙ R)) (N : PresheafOfModules.{w} R) :
    (openExtensionModulePresheaf U hU R M ⟶ N) ≃
      (M ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) R).obj N) where
  toFun α := (openExtensionModuleRestrictionIso U hU R M).inv ≫
    (PresheafOfModules.pushforward₀ (Over.forget U) R).map α
  invFun := openExtensionModuleDesc U hU R
  left_inv α := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    rw [openExtensionModuleDesc_forget, openExtensionModuleRestrict_forget]
    change (openExtensionModulePresheafForgetIso U hU R M).hom ≫
      (openExtensionHomEquiv U hU M.presheaf N.presheaf).symm
        ((openExtensionHomEquiv U hU M.presheaf N.presheaf)
          ((openExtensionModulePresheafForgetIso U hU R M).inv ≫
            (PresheafOfModules.toPresheaf _).map α)) = _
    rw [Equiv.symm_apply_apply]
    simp
  right_inv β := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    rw [openExtensionModuleRestrict_forget, openExtensionModuleDesc_forget]
    simp only [Iso.inv_hom_id_assoc]
    exact (openExtensionHomEquiv U hU M.presheaf N.presheaf).apply_symm_apply
      ((PresheafOfModules.toPresheaf _).map β)

noncomputable def openExtensionModulePresheafAdjunction :
    openExtensionModulePresheafFunctor U hU R ⊣
      PresheafOfModules.pushforward₀ (Over.forget U) R :=
  Adjunction.mkOfHomEquiv {
    homEquiv := openExtensionModuleHomEquiv U hU R
    homEquiv_naturality_left_symm := by
      intro M M' N α β
      apply (PresheafOfModules.toPresheaf _).map_injective
      change (PresheafOfModules.toPresheaf _).map (openExtensionModuleDesc U hU R (α ≫ β)) =
        (PresheafOfModules.toPresheaf _).map
          (openExtensionModuleNatTrans U hU R α ≫ openExtensionModuleDesc U hU R β)
      rw [Functor.map_comp, openExtensionModuleDesc_forget,
        openExtensionModuleNatTrans_forget, openExtensionModuleDesc_forget, Functor.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      have hn := (openExtensionPresheafAdjunction U hU).homEquiv_naturality_left_symm
          ((PresheafOfModules.toPresheaf _).map α)
          (show M'.presheaf ⟶ (Over.forget U).op ⋙ N.presheaf from
            (PresheafOfModules.toPresheaf _).map β)
      simpa only [openExtensionPresheafAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
        openExtensionHomEquiv, Equiv.symm, Equiv.coe_fn_mk] using
        congrArg (fun q => (openExtensionModulePresheafForgetIso U hU R M).hom ≫ q) hn
    homEquiv_naturality_right := by
      intro M N N' α β
      change (openExtensionModuleRestrictionIso U hU R M).inv ≫
        (PresheafOfModules.pushforward₀ (Over.forget U) R).map (α ≫ β) =
          ((openExtensionModuleRestrictionIso U hU R M).inv ≫
            (PresheafOfModules.pushforward₀ (Over.forget U) R).map α) ≫
              (PresheafOfModules.pushforward₀ (Over.forget U) R).map β
      rw [Functor.map_comp, Category.assoc] }

section Sheaves
variable {J : GrothendieckTopology C} (S : Sheaf J RingCat.{r})
  [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

noncomputable def openExtensionModuleSheafAdjunction :
    openExtensionModuleSheafFunctor U hU S ⊣ SheafOfModules.overFunctor S U :=
  ((openExtensionModulePresheafAdjunction U hU S.obj).comp
    (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj))).restrictFullyFaithful
      (SheafOfModules.fullyFaithfulForget (S.over U)) (Functor.FullyFaithful.id _)
        (Iso.refl _) (Iso.refl _)

instance openExtensionModuleSheafFunctor_isLeftAdjoint :
    (openExtensionModuleSheafFunctor U hU S).IsLeftAdjoint :=
  (openExtensionModuleSheafAdjunction U hU S).isLeftAdjoint

instance openExtensionModuleSheafFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (openExtensionModuleSheafFunctor U hU S) := by infer_instance

variable [HasSheafify (J.over U) Ab.{w}] [(J.over U).WEqualsLocallyBijective Ab.{w}]

instance openExtensionModuleSheafFunctor_preservesHomology :
    (openExtensionModuleSheafFunctor U hU S).PreservesHomology := by infer_instance

end Sheaves
end Ladic
