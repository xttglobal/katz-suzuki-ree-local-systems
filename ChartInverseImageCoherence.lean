/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CoverLiftingInverseImage

/-! The comparison between inverse image and sheafification is the
sheafification of the whiskered unit. This description determines its
behavior under composition and changes of site functor. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
set_option quotPrecheck false
universe u v w z
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (A : Type w) [Category.{z} A] [HasSheafify J A] [HasSheafify K A]
    [G.IsCocontinuous J K] [∀ F : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension F]
local notation "adj" => (G.op.ranAdjunction A).comp (sheafificationAdjunction J A)

theorem reductionAdjunction_unit_hom (F : Sheaf K A) :
    ((reductionAdjunction G J K A).unit.app F).hom = (adj).unit.app F.obj := by
  have eq := (adj).map_restrictFullyFaithful_unit_app (L := reductionInverseImage G J K A) (R := G.sheafPushforwardCocontinuous A J K) (fullyFaithfulSheafToPresheaf K A)
    (Functor.FullyFaithful.ofFullyFaithful (𝟭 (Sheaf J A))) (Iso.refl _) (Iso.refl _) F
  exact eq.trans (by simp)

theorem reductionSheafificationIso_inv_app (X : Dᵒᵖ ⥤ A) :
    (reductionSheafificationIso G J K A).inv.app X =
      (presheafToSheaf J A).map (Functor.whiskerLeft G.op (toSheafify K X)) := by
  let a := (G.op.ranAdjunction A).comp (sheafificationAdjunction J A)
  let b := (sheafificationAdjunction K A).comp (reductionAdjunction G J K A)
  change (b.leftAdjointUniq a).inv.app X = _
  rw [Adjunction.leftAdjointUniq_inv_app]
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app,Adjunction.homEquiv_unit]
  change (b.unit.app X) = a.unit.app X ≫ (sheafToPresheaf J A ⋙ G.op.ran).map (((Functor.whiskeringLeft _ _ A).obj G.op ⋙ presheafToSheaf J A).map (toSheafify K X))
  rw [show b.unit.app X = toSheafify K X ≫ ((reductionAdjunction G J K A).unit.app ((presheafToSheaf K A).obj X)).hom from Adjunction.comp_unit_app _ _ _,
    reductionAdjunction_unit_hom]
  exact a.unit.naturality (toSheafify K X)

end Katz.AnalyticSite
