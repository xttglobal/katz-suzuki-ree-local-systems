/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Adjunction.Opposites

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe uC vC uD vD r m
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {H : D ⥤ C} {F : C ⥤ D} (adj : H ⊣ F)
  (S : Cᵒᵖ ⥤ RingCat.{r}) (R : Dᵒᵖ ⥤ RingCat.{r}) (ψ : H.op ⋙ S ⟶ R)

/-- The ring map for direct image, obtained from the specified coefficient
comparison and the counit of the site adjunction. -/
def adjointPresheafRingMap : S ⟶ F.op ⋙ R :=
  (Functor.leftUnitor S).inv ≫ Functor.whiskerRight adj.op.unit S ≫
    (Functor.associator F.op H.op S).hom ≫ Functor.whiskerLeft F.op ψ

theorem adjointPresheafRingMap_triangle (Y : D) :
    (adjointPresheafRingMap adj S R ψ).app (op (H.obj Y)) ≫
      R.map (adj.unit.app Y).op = ψ.app (op Y) := by
  change S.map (adj.counit.app (H.obj Y)).op ≫ ψ.app (op (F.obj (H.obj Y))) ≫
      R.map (adj.unit.app Y).op = _
  rw [← ψ.naturality]
  change S.map (adj.counit.app (H.obj Y)).op ≫
    S.map (H.op.map (adj.unit.app Y).op) ≫ ψ.app (op Y) = _
  rw [← Category.assoc, ← S.map_comp]
  have ht : (adj.counit.app (H.obj Y)).op ≫ H.op.map (adj.unit.app Y).op =
      𝟙 (op (H.obj Y)) := by
    exact congrArg (fun f : H.obj Y ⟶ H.obj Y => f.op) (adj.left_triangle_components Y)
  exact (congrArg (fun f : S.obj (op (H.obj Y)) ⟶ S.obj (op (H.obj Y)) =>
    f ≫ ψ.app (op Y))
      ((congrArg (fun f : op (H.obj Y) ⟶ op (H.obj Y) => S.map f) ht).trans
        (S.map_id (op (H.obj Y))))).trans (Category.id_comp _)

/-- The usual adjunction on underlying additive presheaves restricts to
module morphisms, using exactly the mate coefficient map. -/
noncomputable def adjointModulePresheafHomEquiv
    (M : PresheafOfModules.{m} S) (N : PresheafOfModules.{m} R) :
    ((PresheafOfModules.pushforward₀ H S).obj M ⟶
      (PresheafOfModules.restrictScalars ψ).obj N) ≃
    (M ⟶ (PresheafOfModules.pushforward (adjointPresheafRingMap adj S R ψ)).obj N) where
  toFun α := PresheafOfModules.homMk
    (((adj.op).whiskerLeft Ab.{m}).homEquiv M.presheaf N.presheaf
      ((PresheafOfModules.toPresheaf _).map α)) (fun X s x => by
        change α.app (op (F.obj X.unop))
            (M.map (adj.counit.app X.unop).op (s • x)) =
          (adjointPresheafRingMap adj S R ψ).app X s •
            (show N.obj (op (F.obj X.unop)) from
              α.app (op (F.obj X.unop)) (M.map (adj.counit.app X.unop).op x))
        rw [M.map_smul]
        exact (α.app _).hom.map_smul _ _)
  invFun β := PresheafOfModules.homMk
    ((((adj.op).whiskerLeft Ab.{m}).homEquiv M.presheaf N.presheaf).symm
      ((PresheafOfModules.toPresheaf _).map β)) (fun Y s x => by
        change N.map (adj.unit.app Y.unop).op (β.app (op (H.obj Y.unop)) (s • x)) =
          ψ.app Y s • (show N.obj Y from
            N.map (adj.unit.app Y.unop).op (β.app (op (H.obj Y.unop)) x))
        rw [(β.app _).hom.map_smul]
        change N.map (adj.unit.app Y.unop).op
            ((adjointPresheafRingMap adj S R ψ).app (op (H.obj Y.unop)) s •
              (show N.obj (op (F.obj (H.obj Y.unop))) from
                β.app (op (H.obj Y.unop)) x)) = _
        rw [N.map_smul]
        have hs := congrArg (fun f : S.obj (op (H.obj Y.unop)) ⟶ R.obj Y => f s)
          (adjointPresheafRingMap_triangle adj S R ψ Y.unop)
        exact congrArg (fun a : R.obj Y => a • (show N.obj Y from
          N.map (adj.unit.app Y.unop).op (β.app (op (H.obj Y.unop)) x))) hs)
  left_inv α := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    exact (((adj.op).whiskerLeft Ab.{m}).homEquiv M.presheaf N.presheaf).symm_apply_apply
      ((PresheafOfModules.toPresheaf _).map α)
  right_inv β := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    exact (((adj.op).whiskerLeft Ab.{m}).homEquiv M.presheaf N.presheaf).apply_symm_apply
      ((PresheafOfModules.toPresheaf _).map β)

theorem adjointModulePresheafHomEquiv_forget
    (M : PresheafOfModules.{m} S) (N : PresheafOfModules.{m} R)
    (α : (PresheafOfModules.pushforward₀ H S).obj M ⟶
      (PresheafOfModules.restrictScalars ψ).obj N) :
    (PresheafOfModules.toPresheaf _).map
        (adjointModulePresheafHomEquiv adj S R ψ M N α) =
      ((adj.op).whiskerLeft Ab.{m}).homEquiv M.presheaf N.presheaf
        ((PresheafOfModules.toPresheaf _).map α) := rfl

end Ladic
