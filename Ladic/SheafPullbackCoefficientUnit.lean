/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- An evaluated adjunction unit has the same invertibility for any two
choices of the left adjoint. -/
theorem evaluated_unit_leftAdjointUniq_isIso_iff
    {C D T : Type*} [Category* C] [Category* D] [Category* T]
    {L L' : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) (adj' : L' ⊣ G)
    (V : C ⥤ T) (X : C) :
    IsIso (V.map (adj.unit.app X)) ↔ IsIso (V.map (adj'.unit.app X)) := by
  have h := congrArg (fun f => V.map f)
    (Adjunction.unit_leftAdjointUniq_hom_app adj adj' X)
  rw [← h, Functor.map_comp, isIso_comp_right_iff]

section
variable {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K]
    [∀ (P : Cᵒᵖ ⥤ A), G.op.HasLeftKanExtension P]
    [∀ (P : Cᵒᵖ ⥤ B), G.op.HasLeftKanExtension P]
    [HasWeakSheafify K A] [HasWeakSheafify K B]
    (H : A ⥤ B) [J.HasSheafCompose H] [K.HasSheafCompose H]
    [K.PreservesSheafification H]

/-- The constructed inverse-image unit is the Kan-extension unit followed
by sheafification, as an equality of components. -/
theorem sheafPullbackConstruction_unit_app_app (F : Sheaf J A) (X : Cᵒᵖ) :
    ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A J K).unit.app F).hom.app X =
      (G.op.leftKanExtensionUnit F.obj).app X ≫
        (toSheafify K (G.op.leftKanExtension F.obj)).app (G.op.obj X) := by
  change ((sheafToPresheaf J A).map
    ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A J K).unit.app F)).app X = _
  rw [Functor.sheafPullbackConstruction.sheafAdjunctionContinuous,
    Adjunction.map_restrictFullyFaithful_unit_app]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.map_id, Category.comp_id]
  rw [Adjunction.comp_unit_app, Functor.lanAdjunction_unit]
  let P := G.op.leftKanExtension F.obj
  let Q := sheafToPresheaf K A ⋙ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj G.op
  change (((G.op.leftKanExtensionUnit F.obj ≫
      Functor.whiskerLeft G.op (toSheafify K P)) ≫
        Q.map (𝟙 ((presheafToSheaf K A).obj P)) ≫ 𝟙 _).app X) = _
  rw [Q.map_id]
  let a : F.obj ⟶ G.op ⋙ sheafify K P :=
    G.op.leftKanExtensionUnit F.obj ≫ Functor.whiskerLeft G.op (toSheafify K P)
  have ha : a ≫ 𝟙 _ ≫ 𝟙 _ = a := by simp only [Category.comp_id]
  exact congrArg (fun t : F.obj ⟶ G.op ⋙ sheafify K P => t.app X) ha

/-- Forgetting coefficients commutes with the canonical inverse-image unit
whenever it preserves the relevant Kan extension and sheafification.
In particular, this transfers invertibility of the Type-valued unit to
abelian sheaves once filtered-colimit preservation is supplied. -/
theorem sheafPullback_unit_map_isIso_iff (F : Sheaf J A) (X : Cᵒᵖ)
    [H.PreservesLeftKanExtension F.obj G.op] :
    IsIso (H.map (((G.sheafAdjunctionContinuous A J K).unit.app F).hom.app X)) ↔
      IsIso (((G.sheafAdjunctionContinuous B J K).unit.app
        ((sheafCompose J H).obj F)).hom.app X) := by
  let P := G.op.leftKanExtension F.obj
  let l := H.leftKanExtensionCompIsoOfPreserves F.obj G.op
  let e : sheafify K P ⋙ H ≅ sheafify K (G.op.leftKanExtension (F.obj ⋙ H)) :=
    (sheafifyComposeIso K H P).symm ≪≫
      (sheafToPresheaf K B).mapIso ((presheafToSheaf K B).mapIso l)
  let adjA := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A J K
  let adjB := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G B J K
  have h : H.map ((adjA.unit.app F).hom.app X) ≫ e.hom.app (G.op.obj X) =
      ((adjB.unit.app ((sheafCompose J H).obj F)).hom.app X) := by
    rw [sheafPullbackConstruction_unit_app_app, sheafPullbackConstruction_unit_app_app]
    change H.map ((G.op.leftKanExtensionUnit F.obj).app X ≫
      (toSheafify K P).app (G.op.obj X)) ≫
      ((sheafifyComposeIso K H P).inv.app (G.op.obj X) ≫
        (sheafifyMap K l.hom).app (G.op.obj X)) = _
    rw [Functor.map_comp, Category.assoc, ← Category.assoc
      (H.map ((toSheafify K P).app (G.op.obj X)))]
    have hs := NatTrans.congr_app (sheafComposeIso_inv_fac K H P) (G.op.obj X)
    change H.map ((toSheafify K P).app (G.op.obj X)) ≫
      (sheafifyComposeIso K H P).inv.app (G.op.obj X) =
      (toSheafify K (P ⋙ H)).app (G.op.obj X) at hs
    rw [hs]
    have hn := NatTrans.congr_app (toSheafify_naturality K l.hom) (G.op.obj X)
    change l.hom.app (G.op.obj X) ≫ (toSheafify K _).app (G.op.obj X) =
      (toSheafify K (P ⋙ H)).app (G.op.obj X) ≫
        (sheafifyMap K l.hom).app (G.op.obj X) at hn
    rw [← hn, ← Category.assoc,
      Functor.leftKanExtensionCompIsoOfPreserves_hom_fac_app]
    rfl
  let VA := sheafToPresheaf J A ⋙ (evaluation _ A).obj X ⋙ H
  let VB := sheafToPresheaf J B ⋙ (evaluation _ B).obj X
  change IsIso (VA.map ((G.sheafAdjunctionContinuous A J K).unit.app F)) ↔
    IsIso (VB.map ((G.sheafAdjunctionContinuous B J K).unit.app ((sheafCompose J H).obj F)))
  rw [evaluated_unit_leftAdjointUniq_isIso_iff (G.sheafAdjunctionContinuous A J K) adjA,
    evaluated_unit_leftAdjointUniq_isIso_iff (G.sheafAdjunctionContinuous B J K) adjB]
  change IsIso (H.map ((adjA.unit.app F).hom.app X)) ↔
    IsIso ((adjB.unit.app ((sheafCompose J H).obj F)).hom.app X)
  rw [← h, isIso_comp_right_iff]

end
end Ladic
