/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict

/-! Sections of geometric pullback along an open immersion identify with
sections on that open. Both the module action and the normalization on the
pullback adjunction unit are retained. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} (F : X.Modules) (U : X.Opens)

/-- The canonical structural-ring comparison for an open subscheme. -/
abbrev geometricOpenRingIso : Γ(U, ⊤) ≅ Γ(X, U) := U.topIso

/-- Restriction and pullback are the two left adjoints to pushforward; their
canonical comparison identifies the additive groups of sections. -/
def geometricOpenSectionsAddIso :
    Γ((Scheme.Modules.pullback U.ι).obj F, ⊤) ≅ Γ(F, U) :=
  asIso (((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app F).app ⊤) ≪≫
    F.restrictAppIso U.ι ⊤ ≪≫
      F.presheaf.mapIso (eqToIso U.ι_image_top.symm).op

/-- The same comparison is a module isomorphism over Γ(U,𝒪), with the
target scalar action explicitly transported through U.topIso. -/
def geometricOpenSectionsIso :
    (SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback U.ι).obj F) ≅
      (ModuleCat.restrictScalars U.topIso.hom.hom).obj (F.val.obj (op U)) := by
  let k := (Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app F
  let j := F.restrictAppIso U.ι ⊤
  let l := F.presheaf.mapIso (eqToIso U.ι_image_top.symm).op
  let P : ModuleCat.{u} Γ(U, ⊤) :=
    (SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
      ((Scheme.Modules.pullback U.ι).obj F)
  let Q : ModuleCat.{u} Γ(U, ⊤) :=
    (ModuleCat.restrictScalars U.topIso.hom.hom).obj (F.val.obj (op U))
  refine LinearEquiv.toModuleIso (X₁ := P) (X₂ := Q)
    { toAddEquiv := (geometricOpenSectionsAddIso F U).addCommGroupIsoToAddEquiv
      map_smul' := ?_ }
  intro r x
  change l.hom (j.hom (k.app ⊤ (r • x))) =
    U.topIso.hom r • l.hom (j.hom (k.app ⊤ x))
  have hk := Scheme.Modules.Hom.app_smul k r x
  have hj := Scheme.Modules.smul_restrictAppIso_hom_apply U.ι F ⊤ r (k.app ⊤ x)
  have hl := Scheme.Modules.map_smul F (eqToHom U.ι_image_top.symm)
    ((U.ι.appIso ⊤).inv r) (j.hom (k.app ⊤ x))
  have hr : X.presheaf.map (eqToHom U.ι_image_top.symm).op
      ((U.ι.appIso ⊤).inv r) = U.topIso.hom r := by
    rw [U.ι_appIso]
    rfl
  exact (congrArg (fun z => l.hom (j.hom z)) hk).trans
    ((congrArg (fun z => l.hom z) hj).trans
      (hl.trans (congrArg (fun a : Γ(X, U) => a • l.hom (j.hom (k.app ⊤ x))) hr)))

/-- The module comparison retains exactly the canonical additive map. -/
theorem geometricOpenSectionsIso_apply
    (x : ((Scheme.Modules.pullback U.ι).obj F).val.obj (op ⊤)) :
    (geometricOpenSectionsIso F U).hom x =
      (geometricOpenSectionsAddIso F U).hom x := rfl

/-- Pulling a global section back and then using the open-section comparison
is the original geometric restriction to U. -/
theorem geometricOpenSectionsAddIso_unit :
    ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F).app ⊤ ≫
        (geometricOpenSectionsAddIso F U).hom =
      F.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op := by
  let e := Scheme.Modules.restrictFunctorIsoPullback U.ι
  have hu : ((Scheme.Modules.restrictAdjunction U.ι).unit.app F).app ⊤ ≫
      (e.hom.app F).app ⊤ =
      ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F).app ⊤ :=
    congrArg (fun k => k.app ⊤)
      (Adjunction.unit_leftAdjointUniq_hom_app
        (Scheme.Modules.restrictAdjunction U.ι)
        (Scheme.Modules.pullbackPushforwardAdjunction U.ι) F)
  have hi : (e.hom.app F).app ⊤ ≫ (e.inv.app F).app ⊤ = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app]
    rfl
  have hc : ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F).app ⊤ ≫
      (e.inv.app F).app ⊤ =
      ((Scheme.Modules.restrictAdjunction U.ι).unit.app F).app ⊤ := by
    exact (congrArg (fun k => k ≫ (e.inv.app F).app ⊤) hu.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k => ((Scheme.Modules.restrictAdjunction U.ι).unit.app F).app ⊤ ≫ k)
          hi).trans (Category.comp_id _)))
  let a := homOfLE (U.ι.image_preimage_le (⊤ : X.Opens))
  let b := eqToHom U.ι_image_top.symm
  let t := F.presheaf.map b.op
  have hr : ((Scheme.Modules.restrictAdjunction U.ι).unit.app F).app ⊤ =
      F.presheaf.map a.op :=
    Scheme.Modules.restrictAdjunction_unit_app_app U.ι F ⊤
  have hm : F.presheaf.map a.op ≫ t = F.presheaf.map U.leTop.op :=
    (F.presheaf.map_comp a.op b.op).symm.trans
      (congrArg (fun k => F.presheaf.map k) (Subsingleton.elim _ _))
  exact (Category.assoc
    (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F).app ⊤)
    ((e.inv.app F).app ⊤) t).symm.trans
      ((congrArg (fun k => k ≫ t) hc).trans
        ((congrArg (fun k => k ≫ t) hr).trans hm))

end Ladic
