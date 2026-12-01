/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.AB

/-! The pointwise Kan-extension argument of Mathlib's Functor/Flat.lean,
with independent site-object and site-arrow universes and large abelian
coefficients. This is the universe required by the pro-etale site. The
Kan-evaluation proof is adapted from Mathlib (Joël Riou and Andrew Yang,
Apache 2.0). -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]

def largeAbLanEvaluationIsoColim (F : C ⥤ D) (X : D) :
    F.lan ⋙ (evaluation D Ab.{max u v}).obj X ≅
      (Functor.whiskeringLeft _ _ Ab.{max u v}).obj
        (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents (fun G => IsColimit.coconePointUniqueUpToIso
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
    (colimit.isColimit _)) (fun {G₁ G₂} φ => by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ X).hom_ext
      intro T
      have h₁ := fun (G : C ⥤ Ab.{max u v}) => IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T
      have h₂ := congr_app (F.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc] at h₁ ⊢
      simp only [Functor.lan, Functor.lanUnit] at h₂
      rw [reassoc_of% h₁, NatTrans.naturality_assoc]
      erw [← reassoc_of% h₂, h₁, ι_colimMap, Functor.whiskerLeft_app]
      rfl)

/-- Flatness makes the pointwise Kan indexing categories filtered; AB5
then proves left exactness in the large abelian universe. -/
instance largeAbLan_preservesFiniteLimits (F : C ⥤ D) [RepresentablyFlat F] :
    PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ Ab.{max u v}) ⥤ Dᵒᵖ ⥤ Ab.{max u v}) := by
  letI : AB5OfSize.{v, max u v} Ab.{max u v} :=
    AB5OfSize_of_univLE.{v, max u v, max u v, max u v} _
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{max u v}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
    (F.op.lan : (Cᵒᵖ ⥤ Ab.{max u v}) ⥤ Dᵒᵖ ⥤ Ab.{max u v}) J
  intro X
  haveI : IsFiltered (CostructuredArrow F.op X) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence F (unop X))
  letI : HasExactColimitsOfShape (CostructuredArrow F.op X) Ab.{max u v} :=
    AB5OfSize.ofShape (C := Ab.{max u v}) (CostructuredArrow F.op X)
  letI : PreservesFiniteLimits
      (colim : (CostructuredArrow F.op X ⥤ Ab.{max u v}) ⥤ Ab.{max u v}) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  exact preservesLimitsOfShape_of_natIso (largeAbLanEvaluationIsoColim F.op X).symm

end Ladic
