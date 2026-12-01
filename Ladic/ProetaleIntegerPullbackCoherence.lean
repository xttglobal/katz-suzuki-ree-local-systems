/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleAbInverseImageCoherence
public import Ladic.ProetaleCohomologyPullbackIntegerSections

/-! Coherence of the constant-integer comparison. Morphisms from the
constant integer sheaf are compared on the canonical section 1, using the
adjunction normalization already proved on every object. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] Adjunction.leftAdjointUniq

variable {X Y Z : Scheme.{u}}

theorem proetaleIntegerTranspose_one (f : X ⟶ Y) (U : Y.ProEtᵒᵖ) :
    ((proetaleAbInverseImageAdjunction f).homEquiv
      (constantIntegerSheaf (J := ProEt.topology Y))
      (constantIntegerSheaf (J := ProEt.topology X))
      (proetaleAbInverseImageIntegerIso f).hom).hom.app U
      (constantIntegerSheafOne U) =
    constantIntegerSheafOne ((proetaleBaseChange f).op.obj U) := by
  let TY := constantIntegerSheaf (J := ProEt.topology Y)
  let TX := constantIntegerSheaf (J := ProEt.topology X)
  have ht := (proetaleAbInverseImageAdjunction f).homEquiv_unit TY TX
    (proetaleAbInverseImageIntegerIso f).hom
  exact (congrArg (fun k : TY ⟶
    ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
      (ProEt.topology Y) (ProEt.topology X)).obj TX =>
      k.hom.app U (constantIntegerSheafOne U)) ht).trans
    (proetaleAbInverseImageInteger_unit_one f U.unop)

theorem proetaleIntegerInverseImage_hom_id (X : Scheme.{u}) :
    (proetaleAbInverseImageIdIso X).hom.app (constantIntegerSheaf (J := ProEt.topology X)) =
      (proetaleAbInverseImageIntegerIso (𝟙 X)).hom := by
  let T := constantIntegerSheaf (J := ProEt.topology X)
  let a := proetaleAbInverseImageAdjunction (𝟙 X)
  let δ := proetaleAbPushforwardIdIso X
  have ht : a.homEquiv T T (proetaleAbInverseImageIntegerIso (𝟙 X)).hom = δ.inv.app T := by
    apply integerSheafHom_ext
    intro U
    exact (proetaleIntegerTranspose_one (𝟙 X) U).trans
      (constantIntegerSheafOne_naturality ((proetaleBaseChangeIdIso X).hom.app U.unop).op).symm
  have h := leftAdjointComparison_hom_comp a Adjunction.id δ
    (proetaleAbInverseImageIntegerIso (𝟙 X)).hom (𝟙 T)
    ((congrArg (fun k => k ≫ δ.hom.app T) ht).trans (δ.app T).inv_hom_id)
  exact (Category.comp_id ((proetaleAbInverseImageIdIso X).hom.app T)).symm.trans h

/-- The inverse comparison agrees with identity inverse image. -/
theorem proetaleIntegerInverseImage_inv_id (X : Scheme.{u}) :
    (proetaleAbInverseImageIntegerIso (𝟙 X)).inv ≫
      (proetaleAbInverseImageIdIso X).hom.app (constantIntegerSheaf (J := ProEt.topology X)) = 𝟙 _ :=
  (congrArg (fun k => (proetaleAbInverseImageIntegerIso (𝟙 X)).inv ≫ k)
    (proetaleIntegerInverseImage_hom_id X)).trans
      (proetaleAbInverseImageIntegerIso (𝟙 X)).inv_hom_id

variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The constant-integer hom comparison respects the canonical
composition isomorphism of inverse images. -/
theorem proetaleIntegerInverseImage_hom_comp :
    (proetaleAbInverseImageCompIso f g).hom.app (constantIntegerSheaf (J := ProEt.topology Z)) ≫
      (proetaleAbInverseImageIntegerIso (f ≫ g)).hom =
    (proetaleAbInverseImage f).map (proetaleAbInverseImageIntegerIso g).hom ≫
      (proetaleAbInverseImageIntegerIso f).hom := by
  let TZ := constantIntegerSheaf (J := ProEt.topology Z)
  let TY := constantIntegerSheaf (J := ProEt.topology Y)
  let TX := constantIntegerSheaf (J := ProEt.topology X)
  let af := proetaleAbInverseImageAdjunction f
  let ag := proetaleAbInverseImageAdjunction g
  let ac := ag.comp af
  let δ := proetaleAbPushforwardCompIso f g
  let b := (proetaleAbInverseImage f).map (proetaleAbInverseImageIntegerIso g).hom ≫
    (proetaleAbInverseImageIntegerIso f).hom
  have ht := compositeAdjunction_transpose ag af
    (proetaleAbInverseImageIntegerIso g).hom (proetaleAbInverseImageIntegerIso f).hom
  have hpoint (U : Z.ProEtᵒᵖ) :
      (ac.homEquiv TZ TX b).hom.app U (constantIntegerSheafOne U) =
        constantIntegerSheafOne ((proetaleBaseChange f).op.obj ((proetaleBaseChange g).op.obj U)) := by
    have he := congrArg (fun k : TZ ⟶
        ((proetaleBaseChange g).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Z) (ProEt.topology Y)).obj
        (((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Y) (ProEt.topology X)).obj TX) =>
      k.hom.app U (constantIntegerSheafOne U)) ht
    exact he.trans
      ((congrArg (fun t => (af.homEquiv TY TX (proetaleAbInverseImageIntegerIso f).hom).hom.app
        ((proetaleBaseChange g).op.obj U) t) (proetaleIntegerTranspose_one g U)).trans
          (proetaleIntegerTranspose_one f ((proetaleBaseChange g).op.obj U)))
  apply leftAdjointComparison_hom_comp ac (proetaleAbInverseImageAdjunction (f ≫ g)) δ
  apply integerSheafHom_ext
  intro U
  exact (congrArg ((δ.hom.app TX).hom.app U) (hpoint U)).trans
    ((constantIntegerSheafOne_naturality ((proetaleBaseChangeCompIso f g).hom.app U.unop).op).trans
      (proetaleIntegerTranspose_one (f ≫ g) U).symm)

/-- The inverse comparisons appearing in Ext pullback compose through
the inverse-image comparison, with no equality assumed. -/
theorem proetaleIntegerInverseImage_inv_comp :
    (proetaleAbInverseImageIntegerIso f).inv ≫
      (proetaleAbInverseImage f).map (proetaleAbInverseImageIntegerIso g).inv ≫
      (proetaleAbInverseImageCompIso f g).hom.app
        (constantIntegerSheaf (J := ProEt.topology Z)) =
    (proetaleAbInverseImageIntegerIso (f ≫ g)).inv := by
  apply (cancel_mono (proetaleAbInverseImageIntegerIso (f ≫ g)).hom).mp
  simp only [Category.assoc, proetaleIntegerInverseImage_hom_comp,
    ← Functor.map_comp_assoc, Iso.inv_hom_id]
  let TY := constantIntegerSheaf (J := ProEt.topology Y)
  let L := proetaleAbInverseImage f
  let e := proetaleAbInverseImageIntegerIso f
  exact (congrArg (fun k : L.obj TY ⟶ L.obj TY => e.inv ≫ k ≫ e.hom)
    (L.map_id TY)).trans
    ((congrArg (fun k => e.inv ≫ k) (Category.id_comp e.hom)).trans e.inv_hom_id)

end Ladic
