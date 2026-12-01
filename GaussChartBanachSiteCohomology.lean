/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Ladic.SheafCohomologyRightDerivedSections
import Ladic.InjectiveResolutionMap

/-! The ordinary cohomology comparison for a continuous, cocontinuous,
representably flat functor preserving the final object. This is the
abelian-sheaf argument of Stacks, Tags 00XU and 01FU. The right and
left adjoints of restriction give exactness and preservation of
injectives, respectively. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
universe u v w
variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- Pointwise computation of a left Kan extension, with independent
site hom and object universes. -/
def siteLanEvaluation (F : C ⥤ D) (X : D) (V : Type w) [Category.{max u v} V]
    [∀ Z : D, HasColimitsOfShape (CostructuredArrow F Z) V] :
    F.lan ⋙ (evaluation D V).obj X ≅
      (Functor.whiskeringLeft _ _ V).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents (fun G => IsColimit.coconePointUniqueUpToIso
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _))
    (fun {G₁ G₂} φ => by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ X).hom_ext
      intro T
      have h₁ := fun (G : C ⥤ V) => IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T
      have h₂ := congr_app (F.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc] at h₁ ⊢
      simp only [Functor.lan,Functor.lanUnit] at h₂ ⊢
      rw [reassoc_of% h₁,NatTrans.naturality_assoc,← reassoc_of% h₂,h₁,ι_colimMap,Functor.whiskerLeft_app]
      rfl)

theorem flatSiteLan_exact (F : C ⥤ D) [RepresentablyFlat F] :
    PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ Ab.{max u v}) ⥤ Dᵒᵖ ⥤ Ab.{max u v}) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation _ J
  intro X
  letI : IsFiltered (CostructuredArrow F.op X) := IsFiltered.of_equivalence (structuredArrowOpEquivalence F X.unop)
  letI : AB5OfSize.{v,max u v} Ab.{max u v} := AB5OfSize_of_univLE.{v,max u v,max u v,max u v} Ab.{max u v}
  exact preservesLimitsOfShape_of_natIso (siteLanEvaluation F.op X Ab.{max u v}).symm

variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [F.IsCocontinuous J K] [RepresentablyFlat F]
  [HasSheafify J Ab.{max u v}] [HasSheafify K Ab.{max u v}]
  [HasInjectiveResolutions (Sheaf J Ab.{max u v})] [HasInjectiveResolutions (Sheaf K Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})] [HasExt.{max u v} (Sheaf K Ab.{max u v})]

def siteRestrictionCohomologyEquiv {T : C} (hT : IsTerminal T) (hF : IsTerminal (F.obj T))
    (G : Sheaf K Ab.{max u v}) (n : ℕ) :
    ((F.sheafPushforwardContinuous Ab.{max u v} J K).obj G).H n ≃+ G.H n := by
  let R := F.sheafPushforwardContinuous Ab.{max u v} J K
  let Γ := (sheafSections J Ab.{max u v}).obj (op T)
  let Γ' := (sheafSections K Ab.{max u v}).obj (op (F.obj T))
  letI : R.Additive := {map_add := by intros; rfl}
  letI : R.IsLeftAdjoint := (F.sheafAdjunctionCocontinuous Ab.{max u v} J K).isLeftAdjoint
  letI : R.IsRightAdjoint := (F.sheafAdjunctionContinuous Ab.{max u v} J K).isRightAdjoint
  letI := flatSiteLan_exact F
  letI : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (F.sheafAdjunctionContinuous Ab.{max u v} J K)
  let sections : R ⋙ Γ ≅ Γ' := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  exact (sheafCohomologyRightDerivedSectionsAddEquiv J hT (R.obj G) n).trans
    (((exactPrecompRightDerivedIso R Γ n).app G).addCommGroupIsoToAddEquiv.trans
    (((rightDerivedNatIso _ sections n).app G).addCommGroupIsoToAddEquiv.trans
      (sheafCohomologyRightDerivedSectionsAddEquiv K hF G n).symm))

end Katz.AnalyticSite
