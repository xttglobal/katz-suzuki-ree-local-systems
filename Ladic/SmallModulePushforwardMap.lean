/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SmallModuleSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-! Shrinking a semilinear sheaf morphism preserves its section formula.
This works across sites and does not replace either pushforward. -/

@[expose] public noncomputable section
universe u v w c d s t
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type c} [Category.{s} C] {D : Type d} [Category.{t} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [F.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  (M : SheafOfModules.{v} S) (N : SheafOfModules.{v} R)
  [∀ U, Small.{w} (M.val.obj U)] [∀ V, Small.{w} (N.val.obj V)]
  (b : M ⟶ (SheafOfModules.pushforward φ).obj N)

def smallModulePushforwardMap :
    smallModuleSheaf M ⟶ (SheafOfModules.pushforward φ).obj (smallModuleSheaf N) where
  val :=
    { app U := ModuleCat.ofHom
        (X := (smallModuleSheaf M).val.obj U)
        (Y := ((SheafOfModules.pushforward φ).obj (smallModuleSheaf N)).val.obj U)
        { toFun := fun x => (smallModulePresheafEquiv N.val (F.op.obj U)).symm
            (b.val.app U (smallModulePresheafEquiv M.val U x))
          map_add' := by
            intro x y
            exact (congrArg (smallModulePresheafEquiv N.val (F.op.obj U)).symm
              ((congrArg (b.val.app U) ((smallModulePresheafEquiv M.val U).map_add x y)).trans
                ((b.val.app U).hom.map_add _ _))).trans
              ((smallModulePresheafEquiv N.val (F.op.obj U)).symm.map_add _ _)
          map_smul' := by
            intro r x
            rw [(smallModulePresheafEquiv M.val U).map_smul,
              (b.val.app U).hom.map_smul]
            exact (smallModulePresheafEquiv N.val (F.op.obj U)).symm.map_smul
              (φ.hom.app U r) _ }
      naturality {U V} i := by
        ext x
        apply (smallModulePresheafEquiv N.val (F.op.obj V)).injective
        change (smallModulePresheafEquiv N.val (F.op.obj V))
          ((smallModulePresheafEquiv N.val (F.op.obj V)).symm
            (b.val.app V (smallModulePresheafEquiv M.val V
              ((smallModuleSheaf M).val.map i x)))) =
          (smallModulePresheafEquiv N.val (F.op.obj V))
            ((smallModuleSheaf N).val.map (F.op.map i)
              ((smallModulePresheafEquiv N.val (F.op.obj U)).symm
                (b.val.app U (smallModulePresheafEquiv M.val U x))))
        have hm := smallModulePresheafEquiv_naturality M.val i x
        have hn := smallModulePresheafEquiv_naturality N.val (F.op.map i)
          ((smallModulePresheafEquiv N.val (F.op.obj U)).symm
            (b.val.app U (smallModulePresheafEquiv M.val U x)))
        have hn' := (congrArg
          (fun z : N.val.obj (F.op.obj U) => N.val.map (F.op.map i) z)
          ((smallModulePresheafEquiv N.val (F.op.obj U)).apply_symm_apply
            (b.val.app U (smallModulePresheafEquiv M.val U x))))
        exact ((smallModulePresheafEquiv N.val (F.op.obj V)).apply_symm_apply _).trans
          ((congrArg (b.val.app V) hm).trans
            ((PresheafOfModules.naturality_apply b.val i _).trans
              (hn.trans hn').symm)) }

theorem smallModulePushforwardMap_coordinate (U : Cᵒᵖ)
    (x : (smallModuleSheaf M).val.obj U) :
    smallModulePresheafEquiv N.val (F.op.obj U)
        ((smallModulePushforwardMap φ M N b).val.app U x) =
      b.val.app U (smallModulePresheafEquiv M.val U x) :=
  (smallModulePresheafEquiv N.val (F.op.obj U)).apply_symm_apply _

end Ladic
