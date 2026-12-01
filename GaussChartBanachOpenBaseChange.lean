/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachOpenComparison

/-! Restriction of extension by zero to an arbitrary test. If a
subterminal open has representable inverse image, its constant sheaf
extended by zero restricts to the constant sheaf extended by zero on
that inverse image. The proof computes the right Kan extension at the
universal point of the inverse image. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite Ladic
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
universe u v
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable (F : C ⥤ D) {U : D} {V : C} (i : F.obj V ⟶ U)

def RepresentsOpenPreimage : Prop :=
  ∀ (X : C) (f : F.obj X ⟶ U), ∃! g : X ⟶ V, F.map g ≫ i = f

def preimageInitial (rep : RepresentsOpenPreimage F i) :
    IsInitial (StructuredArrow.mk (T := F.op) i.op) := by
  let lift (Y : StructuredArrow (op U) F.op) := (rep Y.right.unop Y.hom.unop).choose
  have w (Y : StructuredArrow (op U) F.op) : i.op ≫ F.op.map (lift Y).op = Y.hom :=
    Quiver.Hom.unop_inj (rep Y.right.unop Y.hom.unop).choose_spec.1
  apply IsInitial.ofUniqueHom (fun Y => StructuredArrow.homMk (lift Y).op (w Y))
  intro Y f
  apply StructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  exact (rep Y.right.unop Y.hom.unop).choose_spec.2 f.right.unop
    (congrArg Quiver.Hom.unop (StructuredArrow.w f))

variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [F.IsCocontinuous J K]

def preimageSectionsMap :
    F.sheafPushforwardCocontinuous Ab.{max u v} J K ⋙ (sheafSections K Ab.{max u v}).obj (op U) ⟶ (sheafSections J Ab.{max u v}).obj (op V) where
  app X := (F.op.ran.obj X.obj).map i.op ≫ (F.op.ranCounit.app X.obj).app (op V)
  naturality {X Y} f := by
    let α := F.op.ran.map f.hom
    change α.app (op U) ≫ (F.op.ran.obj Y.obj).map i.op ≫ (F.op.ranCounit.app Y.obj).app (op V) =
      ((F.op.ran.obj X.obj).map i.op ≫ (F.op.ranCounit.app X.obj).app (op V)) ≫ f.hom.app (op V)
    rw [← α.naturality_assoc,Category.assoc]
    exact congrArg ((F.op.ran.obj X.obj).map i.op ≫ ·) (congr_app (F.op.ranCounit.naturality f.hom) (op V))

def preimageSectionsIso (rep : RepresentsOpenPreimage F i) :
    F.sheafPushforwardCocontinuous Ab.{max u v} J K ⋙ (sheafSections K Ab.{max u v}).obj (op U) ≅ (sheafSections J Ab.{max u v}).obj (op V) := by
  let α := preimageSectionsMap F i J K
  letI (X : Sheaf J Ab.{max u v}) : IsIso (α.app X) :=
    (F.op.isPointwiseRightKanExtensionRanCounit X.obj (op U)).isIso_π_app_of_isInitial _ (preimageInitial F i rep)
  letI : IsIso α := NatIso.isIso_of_isIso_app α
  exact asIso α

def supportedConstantBaseChange (hU : IsSubterminal U) (hV : IsSubterminal V) (rep : RepresentsOpenPreimage F i)
    [HasSheafify J Ab.{max u v}] [HasSheafify K Ab.{max u v}]
    [HasSheafify (J.over V) Ab.{max u v}] [HasSheafify (K.over U) Ab.{max u v}] :
    supportedConstants U hU K ⋙ F.sheafPushforwardContinuous Ab.{max u v} J K ≅ supportedConstants V hV J :=
  (((supportedConstantsAdj U hU K).comp (F.sheafAdjunctionCocontinuous Ab.{max u v} J K)).ofNatIsoRight
    (preimageSectionsIso F i J K rep)).leftAdjointUniq (supportedConstantsAdj V hV J)

end Katz.AnalyticSite
