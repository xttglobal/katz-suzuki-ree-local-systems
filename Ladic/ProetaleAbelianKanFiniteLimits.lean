/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleBaseChange
public import Ladic.LargeAbSheafPullback
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Category.ULift

/-! Left Kan extension for the pro-etale base-change functor on additive
sheaves' presheaves preserves finite limits. The two site universes are
retained; this extends the small-category-only flat Kan theorem to these
specific sites using its pointwise proof. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite
universe u
variable {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

def proetaleAbelianLanEvaluationIsoColimit (x : X.ProEtᵒᵖ) :
    ((proetaleBaseChange f).op.lan : (Y.ProEtᵒᵖ ⥤ Ab.{u+1}) ⥤ X.ProEtᵒᵖ ⥤ Ab.{u+1}) ⋙
        (evaluation X.ProEtᵒᵖ Ab.{u+1}).obj x ≅
      (Functor.whiskeringLeft _ _ Ab.{u+1}).obj
          (CostructuredArrow.proj (proetaleBaseChange f).op x) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (proetaleBaseChange f).op G x)
      (colimit.isColimit _)) (fun {G₁ G₂} φ => by
        apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
          (proetaleBaseChange f).op G₁ x).hom_ext
        intro T
        have h₁ := fun (G : Y.ProEtᵒᵖ ⥤ Ab.{u+1}) =>
          IsColimit.comp_coconePointUniqueUpToIso_hom
            (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
              (proetaleBaseChange f).op G x) (colimit.isColimit _) T
        have h₂ := congr_app ((proetaleBaseChange f).op.lanUnit.naturality φ) T.left
        dsimp at h₁ h₂ ⊢
        simp only [Category.assoc] at h₁ ⊢
        simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
        rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
          ι_colimMap, Functor.whiskerLeft_app]
        rfl)

instance proetaleAbelianLan_preservesFiniteLimits :
    PreservesFiniteLimits ((proetaleBaseChange f).op.lan :
      (Y.ProEtᵒᵖ ⥤ Ab.{u+1}) ⥤ X.ProEtᵒᵖ ⥤ Ab.{u+1}) :=
  largeAbLan_preservesFiniteLimits.{u+1,u} (proetaleBaseChange f)

end Ladic
