/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ProetaleSliceDirectImage
import Ladic.CoveringCoefficientLift
import Ladic.CoefficientPullback

/-! On a finite covering, the direct-image action is the pullback of functions on the
scheme fibre product. The identities below hold for any pro-étale object. -/
noncomputable section
namespace Katz.CoverCharacter
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
variable {X : Scheme} (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
  (U : X.ProEt)

abbrev directImageUnit := (largeCoefficientPushforward E U.hom).obj (SheafOfModules.unit (largeCoefficientRing U.left E))

def geometricCoverIso :
    (coefficientModuleLiftFunctor X E).obj (coveringModule (coefficientRing X E) U) ≅ directImageUnit E U :=
  coveringCoefficientLiftIso U ≪≫ coveringModuleGeometricIso U (ULift.{1} E)

def geometricDeckMap (d : Aut U) : directImageUnit E U ⟶ directImageUnit E U :=
  (geometricCoverIso E U).inv ≫ (coefficientModuleLiftFunctor X E).map (coveringAut (coefficientRing X E) U d).hom ≫
    (geometricCoverIso E U).hom

def fibreDeckMap (V : X.ProEt) (d : Aut U) : (pullback V.hom U.hom : Scheme) ⟶ (pullback V.hom U.hom : Scheme) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ d.inv.left)
    (by rw [Category.assoc,show d.inv.left ≫ U.hom = U.hom from d.inv.w,pullback.condition])

private theorem fibreDeck_conjugation (V : X.ProEt) (d : Aut U) :
    ((proetaleSliceStarIso U).inv.app V).left ≫ (prod.map d.inv (𝟙 V)).left ≫
      ((proetaleSliceStarIso U).hom.app V).left = fibreDeckMap U V d := by
  let i := (proetaleProdIsoPullback U V) ≪≫ pullbackSymmetry _ _
  change i.inv ≫ (prod.map d.inv (𝟙 V)).left ≫ i.hom = _
  apply (cancel_epi i.hom).mp
  simp only [Iso.hom_inv_id_assoc]
  apply pullback.hom_ext
  · have h : i.hom ≫ pullback.fst V.hom U.hom = (prod.snd : U ⨯ V ⟶ V).left := by simp [i]
    rw [Category.assoc,h,Category.assoc,fibreDeckMap,pullback.lift_fst,h]
    exact congrArg (fun f : U ⨯ V ⟶ V => f.left) ((prod.map_snd d.inv (𝟙 V)).trans (Category.comp_id _))
  · have h : i.hom ≫ pullback.snd V.hom U.hom = (prod.fst : U ⨯ V ⟶ U).left := by simp [i]
    rw [Category.assoc,h,Category.assoc,fibreDeckMap,pullback.lift_snd,← Category.assoc,h]
    exact congrArg (fun f : U ⨯ V ⟶ U => f.left) (prod.map_fst d.inv (𝟙 V))

/-- The inverse deck map in the covering action acts on the second factor
of V ×_X U. In particular this is ordinary contravariant pullback. -/
theorem geometricDeckMap_apply (V : X.ProEt) (d : Aut U)
    (φ : (directImageUnit E U).val.obj (op V)) (z : (pullback V.hom U.hom : Scheme)) :
    (show C((pullback V.hom U.hom : Scheme),ULift.{1} E) from (geometricDeckMap E U d).val.app (op V) φ) z =
      (show C((pullback V.hom U.hom : Scheme),ULift.{1} E) from φ) ((fibreDeckMap U V d).base.hom z) := by
  let q : C((pullback V.hom U.hom : Scheme),ULift.{1} E) := φ
  change q (((((proetaleSliceStarIso U).inv.app V).left ≫ (prod.map d.inv (𝟙 V)).left ≫
    ((proetaleSliceStarIso U).hom.app V).left)).base.hom z) = _
  rw [fibreDeck_conjugation]
  rfl
end Katz.CoverCharacter
