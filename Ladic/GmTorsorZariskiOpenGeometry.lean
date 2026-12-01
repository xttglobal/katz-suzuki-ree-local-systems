/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.ProetaleZariskiModule
public import Ladic.ProetaleOpenTorsorLine

/-! The nested-open comparison in the pro-etale site, including its
structural-ring compatibility. These are geometric maps, not chosen
identifications of section sets. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

/-- An open inside Y, viewed over X, is the image-open object of X. -/
def openImmersionProetaleImageIso (V : Y.Opens) :
    (proetaleCompose j).obj (ProEt.mk V.ι) ≅ ProEt.mk (j ''ᵁ V).ι :=
  MorphismProperty.Over.isoMk (j.isoImage V) (j.isoImage_hom_ι V)

theorem openImmersionProetaleImageIso_naturality {V W : Y.Opens} (f : V ⟶ W) :
    (proetaleCompose j).map ((opensToProetale Y).map f) ≫
        (openImmersionProetaleImageIso j W).hom =
      (openImmersionProetaleImageIso j V).hom ≫
        (opensToProetale X).map (j.opensFunctor.map f) := by
  apply MorphismProperty.Over.Hom.ext
  exact (j.isoImage_hom_homOfLE V W f.le).symm

/-- On the exact image open, isoImage is the restriction of j. -/
theorem openImmersion_isoImage_hom_eq_resLE (V : Y.Opens) :
    (j.isoImage V).hom = j.resLE (j ''ᵁ V) V (j.preimage_image_eq V).ge := by
  apply (cancel_mono (j ''ᵁ V).ι).mp
  exact (j.isoImage_hom_ι V).trans (j.resLE_comp_ι (j.preimage_image_eq V).ge).symm

/-- The canonical open-ring square for the nested-open isomorphism. -/
theorem openImmersion_isoImage_topIso (V : Y.Opens) :
    (j ''ᵁ V).topIso.hom ≫ (j.appIso V).hom =
      (j.isoImage V).hom.appTop ≫ V.topIso.hom := by
  have h := (arrowResLEAppIso j (j ''ᵁ V) V (j.preimage_image_eq V).ge).hom.w
  calc
    _ = (j ''ᵁ V).topIso.hom ≫
        j.appLE (j ''ᵁ V) V (j.preimage_image_eq V).ge :=
      congrArg (fun k => (j ''ᵁ V).topIso.hom ≫ k) (j.appIso_hom' V)
    _ = (j.resLE (j ''ᵁ V) V (j.preimage_image_eq V).ge).appTop ≫ V.topIso.hom := h
    _ = _ := congrArg (fun k : V.toScheme ⟶ (j ''ᵁ V).toScheme =>
      k.appTop ≫ V.topIso.hom) (openImmersion_isoImage_hom_eq_resLE j V).symm

/-- Scalar restriction through the nested-open comparison is exactly the
scalar action on the smaller scheme. -/
theorem openImmersion_isoImage_scalar (V : Y.Opens) (r : Γ(Y, V)) :
    (j.isoImage V).hom.appTop ((j ''ᵁ V).topIso.inv ((j.appIso V).inv r)) =
      V.topIso.inv r := by
  apply (ConcreteCategory.bijective_of_isIso V.topIso.hom).injective
  exact (ConcreteCategory.congr_hom (openImmersion_isoImage_topIso j V)
      ((j ''ᵁ V).topIso.inv ((j.appIso V).inv r))).symm.trans
    ((congrArg (fun z => (j.appIso V).hom z)
      (ConcreteCategory.congr_hom (j ''ᵁ V).topIso.inv_hom_id ((j.appIso V).inv r))).trans
      ((ConcreteCategory.congr_hom (j.appIso V).inv_hom_id r).trans
        (ConcreteCategory.congr_hom V.topIso.inv_hom_id r).symm))

end Ladic
