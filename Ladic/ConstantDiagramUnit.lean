/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ConstantDiagramForgetAb

/-! The canonical constant-sheaf comparison preserves the sheafification
unit. This records the normalization before specializing to a large site. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u v
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {D B I : Type*} [Category D] [Category B] [Category I]
  (U : D ⥤ B) [HasWeakSheafify J D] [HasWeakSheafify J B]
  [J.HasSheafCompose U] [J.PreservesSheafification U]

theorem constantCommuteCompose_inv_unit (d : D) :
    toSheafify J ((Functor.const Cᵒᵖ).obj (U.obj d)) ≫
        ((constantCommuteCompose J U).inv.app d).hom =
      (Functor.constComp Cᵒᵖ d U).inv ≫
        Functor.whiskerRight (toSheafify J ((Functor.const Cᵒᵖ).obj d)) U := by
  let e := (sheafToPresheaf J B).mapIso ((constantCommuteCompose J U).app d)
  apply (cancel_mono e.hom).mp
  change (_ ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ = ((Functor.constComp Cᵒᵖ d U).inv ≫ _) ≫
    ((constantCommuteCompose J U).hom.app d).hom
  rw [constantCommuteCompose_hom_app_hom]
  simp only [Category.assoc, sheafComposeIso_inv_fac_assoc,
    ← toSheafify_naturality, Iso.inv_hom_id_assoc]

theorem constantDiagramComposeIso_inv_app (F : I ⥤ D) (i : I) :
    (constantDiagramComposeIso J U F).inv.app i =
      (constantCommuteCompose J U).inv.app (F.obj i) := by
  simp [constantDiagramComposeIso]

end Ladic
