/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryModuleHomGluing

/-! A morphism on an open chart determines a locally linear map on every
original subopen of its image. All section transports come from the
image/preimage equality. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

theorem nativeOpenChartImagePreimage (W : X.Opens) (hW : W ≤ j.opensRange) :
    j ''ᵁ j ⁻¹ᵁ W = W :=
  (j.image_preimage_eq_opensRange_inf W).trans (inf_eq_right.mpr hW)

def nativeOpenRestrictionSubopenPreimageFunctor :
    nativeSubopenCategory j.opensRange ⥤ Y.Opens :=
  nativeSubopenInclusion j.opensRange ⋙ Opens.map j.base

def nativeOpenRestrictionSubopenSectionIso (M : X.Modules)
    (W : X.Opens) (hW : W ≤ j.opensRange) :
    Γ(M, W) ≅ Γ(M.restrict j, j ⁻¹ᵁ W) :=
  M.presheaf.mapIso (eqToIso (nativeOpenChartImagePreimage j W hW)).op ≪≫
    (M.restrictAppIso j (j ⁻¹ᵁ W)).symm

def nativeOpenRestrictionSubopenSectionsIso (M : X.Modules) :
    (nativeSubopenInclusion j.opensRange).op ⋙ M.presheaf ≅
      (nativeOpenRestrictionSubopenPreimageFunctor j).op ⋙ (M.restrict j).presheaf :=
  NatIso.ofComponents
    (fun W => nativeOpenRestrictionSubopenSectionIso j M W.unop.obj W.unop.property)
    (by
      intro W V f
      change M.presheaf.map _ ≫ M.presheaf.map _ =
        M.presheaf.map _ ≫ M.presheaf.map _
      rw [← M.presheaf.map_comp, ← M.presheaf.map_comp]
      congr 1 <;> exact Subsingleton.elim _ _)

theorem nativeOpenRestrictionSubopenSectionIso_smul (M : X.Modules)
    (W : X.Opens) (hW : W ≤ j.opensRange) (r : Γ(X, W)) (m : Γ(M, W)) :
    (nativeOpenRestrictionSubopenSectionIso j M W hW).hom (r • m) =
      (j.appIso (j ⁻¹ᵁ W)).hom
          (X.presheaf.map (eqToHom (nativeOpenChartImagePreimage j W hW)).op r) •
        (nativeOpenRestrictionSubopenSectionIso j M W hW).hom m := by
  let a := (eqToHom (nativeOpenChartImagePreimage j W hW)).op
  have hs := Scheme.Modules.map_smul M a.unop r m
  have ht := ConcreteCategory.congr_hom
    (Scheme.Modules.smul_restrictAppIso_inv j M (j ⁻¹ᵁ W)
      (X.presheaf.map a r)) (M.presheaf.map a m)
  change (M.restrictAppIso j (j ⁻¹ᵁ W)).inv (M.presheaf.map a (r • m)) = _
  exact (congrArg (M.restrictAppIso j (j ⁻¹ᵁ W)).inv hs).trans ht

theorem nativeOpenRestrictionSubopenSectionIso_inv_smul (M : X.Modules)
    (W : X.Opens) (hW : W ≤ j.opensRange) (r : Γ(X, W))
    (m : Γ(M.restrict j, j ⁻¹ᵁ W)) :
    (nativeOpenRestrictionSubopenSectionIso j M W hW).inv
        ((j.appIso (j ⁻¹ᵁ W)).hom
          (X.presheaf.map (eqToHom (nativeOpenChartImagePreimage j W hW)).op r) • m) =
      r • (nativeOpenRestrictionSubopenSectionIso j M W hW).inv m := by
  apply (nativeOpenRestrictionSubopenSectionIso j M W hW).addCommGroupIsoToAddEquiv.injective
  change (nativeOpenRestrictionSubopenSectionIso j M W hW).hom
      ((nativeOpenRestrictionSubopenSectionIso j M W hW).inv _) =
    (nativeOpenRestrictionSubopenSectionIso j M W hW).hom
      (r • (nativeOpenRestrictionSubopenSectionIso j M W hW).inv m)
  rw [Iso.inv_hom_id_apply, nativeOpenRestrictionSubopenSectionIso_smul,
    Iso.inv_hom_id_apply]

def nativeOpenRestrictionSubopenHom {M N : X.Modules}
    (p : M.restrict j ⟶ N.restrict j) :
    (nativeSubopenInclusion j.opensRange).op ⋙ M.presheaf ⟶
      (nativeSubopenInclusion j.opensRange).op ⋙ N.presheaf :=
  (nativeOpenRestrictionSubopenSectionsIso j M).hom ≫
    Functor.whiskerLeft (nativeOpenRestrictionSubopenPreimageFunctor j).op p.mapPresheaf ≫
      (nativeOpenRestrictionSubopenSectionsIso j N).inv

theorem nativeOpenRestrictionSubopenHom_smul {M N : X.Modules}
    (p : M.restrict j ⟶ N.restrict j) (W : X.Opens) (hW : W ≤ j.opensRange)
    (r : Γ(X, W)) (m : Γ(M, W)) :
    (nativeOpenRestrictionSubopenHom j p).app (op ⟨W, hW⟩) (r • m) =
      r • (show Γ(N, W) from
        (nativeOpenRestrictionSubopenHom j p).app (op ⟨W, hW⟩) m) := by
  change (nativeOpenRestrictionSubopenSectionIso j N W hW).inv
      (p.app (j ⁻¹ᵁ W)
        ((nativeOpenRestrictionSubopenSectionIso j M W hW).hom (r • m))) =
    r • (nativeOpenRestrictionSubopenSectionIso j N W hW).inv
      (p.app (j ⁻¹ᵁ W)
        ((nativeOpenRestrictionSubopenSectionIso j M W hW).hom m))
  rw [nativeOpenRestrictionSubopenSectionIso_smul, Scheme.Modules.Hom.app_smul,
    nativeOpenRestrictionSubopenSectionIso_inv_smul]

theorem nativeOpenRestrictionSubopenHom_image_app {M N : X.Modules}
    (p : M.restrict j ⟶ N.restrict j) (W : Y.Opens) :
    (nativeOpenRestrictionSubopenHom j p).app
        (op ⟨j ''ᵁ W, j.image_le_opensRange W⟩) = p.app W := by
  let a := (eqToHom (j.preimage_image_eq W)).op
  let b := (eqToHom (j.preimage_image_eq W).symm).op
  have hm :
      (nativeOpenRestrictionSubopenSectionIso j M (j ''ᵁ W)
        (j.image_le_opensRange W)).hom = (M.restrict j).presheaf.map a := by
    change M.presheaf.map _ = M.presheaf.map _
    congr 1 <;> exact Subsingleton.elim _ _
  have hn :
      (nativeOpenRestrictionSubopenSectionIso j N (j ''ᵁ W)
        (j.image_le_opensRange W)).inv = (N.restrict j).presheaf.map b := by
    change N.presheaf.map _ = N.presheaf.map _
    congr 1 <;> exact Subsingleton.elim _ _
  have hp := p.mapPresheaf.naturality a
  change (M.restrict j).presheaf.map a ≫ p.app (j ⁻¹ᵁ j ''ᵁ W) =
    p.app W ≫ (N.restrict j).presheaf.map a at hp
  change
    (nativeOpenRestrictionSubopenSectionIso j M (j ''ᵁ W)
      (j.image_le_opensRange W)).hom ≫ p.app (j ⁻¹ᵁ j ''ᵁ W) ≫
    (nativeOpenRestrictionSubopenSectionIso j N (j ''ᵁ W)
      (j.image_le_opensRange W)).inv = p.app W
  rw [hm, hn, ← Category.assoc, hp, Category.assoc,
    ← (N.restrict j).presheaf.map_comp]
  have hab : a ≫ b = 𝟙 (op W) := Subsingleton.elim _ _
  rw [hab, (N.restrict j).presheaf.map_id, Category.comp_id]

end Ladic
