/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DenseModuleStructure

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section
variable {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K] [G.IsCoverDense K] [G.IsLocallyFull K]
    [K.HasSheafCompose (forget Ab.{v})]
    (R : Sheaf K RingCat.{v}) (N : Sheaf K Ab.{v})
    (M : SheafOfModules.{v} ((G.sheafPushforwardContinuous RingCat.{v} J K).obj R))
    (e : (G.sheafPushforwardContinuous Ab.{v} J K).obj N ≅
      (SheafOfModules.toSheaf _).obj M)

/-- The affine module action, transported to the restriction of its
abelian-sheaf extension. -/
noncomputable def denseRestrictedScalarAction :
    G.op ⋙ moduleScalarPairs R N ⟶ G.op ⋙ N.obj ⋙ forget Ab.{v} where
  app V := ↾fun x => e.inv.hom.app V
    (@SMul.smul (R.obj.obj (G.op.obj V)) (M.val.obj V) inferInstance x.1 (e.hom.hom.app V x.2))
  naturality {U V} f := by
    ext x
    have hh (m : N.obj.obj (G.op.obj U)) :
        e.hom.hom.app V (N.obj.map (G.op.map f) m) =
          M.val.map f (e.hom.hom.app U m) :=
      congrArg (fun z => z m) (e.hom.hom.naturality f)
    have hi (m : M.val.obj U) :
        e.inv.hom.app V (M.val.map f m) =
          N.obj.map (G.op.map f) (e.inv.hom.app U m) :=
      congrArg (fun z => z m) (e.inv.hom.naturality f)
    change e.inv.hom.app V (@SMul.smul (R.obj.obj (G.op.obj V)) (M.val.obj V) inferInstance
      (R.obj.map (G.op.map f) x.1) (e.hom.hom.app V (N.obj.map (G.op.map f) x.2))) =
        N.obj.map (G.op.map f) (e.inv.hom.app U
          (@SMul.smul (R.obj.obj (G.op.obj U)) (M.val.obj U) inferInstance x.1 (e.hom.hom.app U x.2)))
    calc
      _ = e.inv.hom.app V (@SMul.smul (R.obj.obj (G.op.obj V)) (M.val.obj V) inferInstance
          (R.obj.map (G.op.map f) x.1) (M.val.map f (e.hom.hom.app U x.2))) :=
        congrArg (fun n : M.val.obj V => e.inv.hom.app V
          (@SMul.smul (R.obj.obj (G.op.obj V)) (M.val.obj V) inferInstance
            (R.obj.map (G.op.map f) x.1) n)) (hh x.2)
      _ = e.inv.hom.app V (M.val.map f
          (@SMul.smul (R.obj.obj (G.op.obj U)) (M.val.obj U) inferInstance
            x.1 (e.hom.hom.app U x.2))) :=
        congrArg (fun n => e.inv.hom.app V n) (M.val.map_smul f x.1 (e.hom.hom.app U x.2)).symm
      _ = _ := hi _

noncomputable abbrev denseRestrictedModule (V : Cᵒᵖ) :
    Module (R.obj.obj (G.op.obj V)) (N.obj.obj (G.op.obj V)) := by
  let a : N.obj.obj (G.op.obj V) ≃+ M.val.obj V :=
    (((sheafToPresheaf J Ab.{v}).mapIso e).app V).addCommGroupIsoToAddEquiv
  exact a.module (R.obj.obj (G.op.obj V))

theorem denseRestrictedScalarAction_eq (V : Cᵒᵖ) (r : R.obj.obj (G.op.obj V))
    (m : N.obj.obj (G.op.obj V)) :
    (denseRestrictedScalarAction G J K R N M e).app V (r, m) =
      @SMul.smul _ _ (denseRestrictedModule G J K R N M e V).toSMul r m := rfl

/-- Reconstruct the ambient module sheaf from an extension of its underlying
abelian sheaf. -/
noncomputable def denseModuleExtension : SheafOfModules.{v} R :=
  denseModuleSheaf G K R N (denseRestrictedScalarAction G J K R N M e)
    (denseRestrictedModule G J K R N M e) (denseRestrictedScalarAction_eq G J K R N M e)

/-- The abelian restriction isomorphism respects the descended module
structures, hence is an isomorphism of module sheaves. -/
noncomputable def denseModuleExtensionRestrictionIso :
    (siteModuleRestriction G J K R).obj (denseModuleExtension G J K R N M e) ≅ M := by
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun V => ?_) ?_
  · let Z := ((siteModuleRestriction G J K R).obj
        (denseModuleExtension G J K R N M e)).val.obj V
    letI : Module (R.obj.obj (G.op.obj V)) Z := Z.isModule
    letI : Module (R.obj.obj (G.op.obj V)) (M.val.obj V) := (M.val.obj V).isModule
    let a : Z ≃+ M.val.obj V :=
      (((sheafToPresheaf J Ab.{v}).mapIso e).app V).addCommGroupIsoToAddEquiv
    let l : Z ≃ₗ[R.obj.obj (G.op.obj V)] M.val.obj V := {
      toAddEquiv := a
      map_smul' := fun r m => by
        change e.hom.hom.app V
          (denseScalarAction G K R N (denseRestrictedScalarAction G J K R N M e)
            (G.op.obj V) r m) =
              @SMul.smul (R.obj.obj (G.op.obj V)) (M.val.obj V) inferInstance r (e.hom.hom.app V m)
        exact (congrArg (fun n => e.hom.hom.app V n)
          (denseScalarAction_image G K R N (denseRestrictedScalarAction G J K R N M e) V r m)).trans
            (congrArg (fun z => z.hom.app V
              (@SMul.smul (R.obj.obj (G.op.obj V)) (M.val.obj V) inferInstance r (e.hom.hom.app V m)))
              e.inv_hom_id) }
    exact l.toModuleIso
  · intro U V f
    apply ConcreteCategory.hom_ext
    intro m
    exact congrArg (fun z => z m) (e.hom.hom.naturality f)

end

section
variable {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K] [G.IsCoverDense K] [G.IsLocallyFull K]
    [K.HasSheafCompose (forget Ab.{v})]
    (R : Sheaf K RingCat.{v}) [(G.sheafPushforwardContinuous Ab.{v} J K).IsEquivalence]

/-- Dense-site equivalence for sheaves of modules, obtained by
descending scalar multiplication along the abelian-sheaf equivalence. -/
noncomputable def denseModuleEquivalence :
    SheafOfModules.{v} R ≌
      SheafOfModules.{v} ((G.sheafPushforwardContinuous RingCat.{v} J K).obj R) := by
  let T := G.sheafPushforwardContinuous Ab.{v} J K
  letI : (siteModuleRestriction G J K R).EssSurj := ⟨fun M => by
    let N := T.objPreimage ((SheafOfModules.toSheaf _).obj M)
    let e := T.objObjPreimageIso ((SheafOfModules.toSheaf _).obj M)
    exact ⟨denseModuleExtension G J K R N M e,
      ⟨denseModuleExtensionRestrictionIso G J K R N M e⟩⟩⟩
  letI : (siteModuleRestriction G J K R).IsEquivalence := {}
  exact (siteModuleRestriction G J K R).asEquivalence

end
end Ladic
