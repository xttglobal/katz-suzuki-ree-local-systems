/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/-
The Kan-evaluation proof below is adapted from Mathlib's Functor/Flat.lean.
Copyright (c) 2021 Andrew Yang. Released under Apache 2.0 license.
-/
public import Mathlib.CategoryTheory.Sites.Pullback

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]

/-- Pointwise Kan-extension evaluation in a coefficient universe containing the
objects and morphisms of both sites. This is the proof of mathlib's
`CategoryTheory.lanEvaluationIsoColim`, with independent object and hom universes. -/
noncomputable def largeSetLanEvaluationIsoColim (F : C ⥤ D) (X : D) :
    F.lan ⋙ (evaluation D (Type (max u v))).obj X ≅
      (Functor.whiskeringLeft _ _ (Type (max u v))).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents (fun G => IsColimit.coconePointUniqueUpToIso
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
    (colimit.isColimit _)) (fun {G₁ G₂} φ => by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ X).hom_ext
      intro T
      have h₁ := fun (G : C ⥤ Type (max u v)) => IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T
      have h₂ := congr_app (F.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc] at h₁ ⊢
      simp only [Functor.lan, Functor.lanUnit] at h₂
      rw [reassoc_of% h₁, NatTrans.naturality_assoc]
      erw [← reassoc_of% h₂, h₁, ι_colimMap, Functor.whiskerLeft_app]
      rfl)

/-- Flat left Kan extension preserves finite limits in the large set universe. -/
noncomputable instance largeSetLan_preservesFiniteLimits (F : C ⥤ D) [RepresentablyFlat F] :
    PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ Type (max u v)) ⥤ Dᵒᵖ ⥤ Type (max u v)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{max u v}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation (F.op.lan : (Cᵒᵖ ⥤ Type (max u v)) ⥤
    Dᵒᵖ ⥤ Type (max u v)) J
  intro X
  haveI : IsFiltered (CostructuredArrow F.op X) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence F (unop X))
  exact preservesLimitsOfShape_of_natIso (largeSetLanEvaluationIsoColim F.op X).symm

end Ladic
