/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualGmReeTorsorMonodromy
public import Ree.ActualGmMarkedNormalization
public import Ladic.ProetaleCover

/-! The original equation torsor on standard Gm is a torsor object of its
small pro-etale site. Its deck coproduct map is an isomorphism by the
original scheme-level torsor identity, including both projections. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def reeActualMarkedGmCover {n : ℕ} (hn : 1 ≤ n) :
    (reeFreeSourceOpen n).toScheme ⟶ actualGm n :=
  reeFreeCover n ≫ (reeGmMarkedNormalization hn).openIso.hom

instance reeActualMarkedGmCover_etale {n : ℕ} (hn : 1 ≤ n) : Etale (reeActualMarkedGmCover hn) :=
  inferInstanceAs (Etale (reeFreeCover n ≫ (reeGmMarkedNormalization hn).openIso.hom))

instance reeActualMarkedGmCover_finite {n : ℕ} (hn : 1 ≤ n) : IsFinite (reeActualMarkedGmCover hn) :=
  inferInstanceAs (IsFinite (reeFreeCover n ≫ (reeGmMarkedNormalization hn).openIso.hom))

theorem reeActualMarkedGmCover_constants {n : ℕ} (hn : 1 ≤ n) :
    reeActualMarkedGmCover hn ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (LaurentTower.Constants n) (LaurentPolynomial (LaurentTower.Constants n)))) =
      (reeFreeSourceOpen n).ι ≫ equationStructure n := by
  rw [reeActualMarkedGmCover, Category.assoc, reeGmMarkedNormalization_constants,
    ← Category.assoc]
  rw [show reeFreeCover n ≫ (reeFreeBaseOpen n).ι =
      (reeFreeSourceOpen n).ι ≫ reeQuotientCurve n from morphismRestrict_ι _ _]
  rw [Category.assoc, reeQuotientCurve_over_constants]

def reeActualGmProetaleObject {n : ℕ} (hn : 1 ≤ n) : (actualGm n).ProEt :=
  ProEt.mk (reeActualMarkedGmCover hn)

def reeActualGmProetaleAction {n : ℕ} (hn : 1 ≤ n) :
    ReeMatrixGroup n →* Aut (reeActualGmProetaleObject hn) where
  toFun g := MorphismProperty.Over.isoMk (reeFreeAction n g) (by
    change reeFreeActionHom n g ≫ (reeFreeCover n ≫ (reeGmMarkedNormalization hn).openIso.hom) = _
    rw [← Category.assoc, reeFreeActionHom_cover]
    rfl)
  map_one' := by
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    exact reeFreeActionHom_one n
  map_mul' g h := by
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    exact reeFreeActionHom_mul n g h

def reeActualGmRelationIso {n : ℕ} (hn : 1 ≤ n) :
    pullback (reeActualGmProetaleObject hn).hom (reeActualGmProetaleObject hn).hom ≅
      reeFreeRelation n where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    apply (cancel_mono (reeGmMarkedNormalization hn).openIso.hom).mp
    rw [Category.assoc, Category.assoc]
    exact pullback.condition)
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    change pullback.fst _ _ ≫ (reeFreeCover n ≫ (reeGmMarkedNormalization hn).openIso.hom) =
      pullback.snd _ _ ≫ (reeFreeCover n ≫ (reeGmMarkedNormalization hn).openIso.hom)
    rw [← Category.assoc, ← Category.assoc, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc]

def reeFreeTorsorIndexInverse (n : ℕ) : reeFreeTorsorSource n ≅ reeFreeTorsorSource n where
  hom := Sigma.desc (fun g : ReeMatrixGroup n =>
    Sigma.ι (fun _ : ReeMatrixGroup n => (reeFreeSourceOpen n).toScheme) g⁻¹)
  inv := Sigma.desc (fun g : ReeMatrixGroup n =>
    Sigma.ι (fun _ : ReeMatrixGroup n => (reeFreeSourceOpen n).toScheme) g⁻¹)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro g
    simp only [← Category.assoc, Sigma.ι_desc, inv_inv]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    apply Sigma.hom_ext
    intro g
    simp only [← Category.assoc, Sigma.ι_desc, inv_inv]
    exact (Category.comp_id _).symm

def reeActualGmDeckTargetIso {n : ℕ} (hn : 1 ≤ n) :
    (reeActualGmProetaleObject hn ⨯ reeActualGmProetaleObject hn).left ≅ reeFreeRelation n :=
  proetaleProdIsoPullback _ _ ≪≫ pullbackSymmetry _ _ ≪≫ reeActualGmRelationIso hn

theorem reeActualGmDeckMap_comparison {n : ℕ} (hn : 1 ≤ n) :
    proetaleDeckMap (reeActualGmProetaleAction hn) ≫ (reeActualGmDeckTargetIso hn).hom =
      (reeFreeTorsorIndexInverse n).hom ≫ reeFreeTorsorMap n := by
  apply Sigma.hom_ext
  intro g
  change Sigma.ι (fun _ : ReeMatrixGroup n => (reeFreeSourceOpen n).toScheme) g ≫
      proetaleDeckMap (reeActualGmProetaleAction hn) ≫ (reeActualGmDeckTargetIso hn).hom =
    Sigma.ι (fun _ : ReeMatrixGroup n => (reeFreeSourceOpen n).toScheme) g ≫
      (reeFreeTorsorIndexInverse n).hom ≫ reeFreeTorsorMap n
  simp only [← Category.assoc, proetaleDeckMap, reeFreeTorsorIndexInverse, Sigma.ι_desc]
  apply pullback.hom_ext
  · simp only [reeActualGmDeckTargetIso, Iso.trans_hom, reeActualGmRelationIso,
      Category.assoc, pullback.lift_fst, pullbackSymmetry_hom_comp_fst,
      proetaleProdIsoPullback_hom_snd, reeFreeTorsorMap_component, reeFreeActionGraph_fst]
    change (prod.lift (𝟙 _) ((reeActualGmProetaleAction hn) g).inv ≫
      (prod.snd : reeActualGmProetaleObject hn ⨯ reeActualGmProetaleObject hn ⟶ _)).left = _
    rw [prod.lift_snd]
    rfl
  · simp only [reeActualGmDeckTargetIso, Iso.trans_hom, reeActualGmRelationIso,
      Category.assoc, pullback.lift_snd, pullbackSymmetry_hom_comp_snd,
      proetaleProdIsoPullback_hom_fst, reeFreeTorsorMap_component, reeFreeActionGraph_snd]
    change (prod.lift (𝟙 _) ((reeActualGmProetaleAction hn) g).inv ≫
      (prod.fst : reeActualGmProetaleObject hn ⨯ reeActualGmProetaleObject hn ⟶ _)).left = _
    rw [prod.lift_fst]
    rfl

instance reeActualGmDeckMap_isIso {n : ℕ} (hn : 1 ≤ n) :
    IsIso (proetaleDeckMap (reeActualGmProetaleAction hn)) := by
  have he : proetaleDeckMap (reeActualGmProetaleAction hn) =
      (reeFreeTorsorIndexInverse n).hom ≫ reeFreeTorsorMap n ≫
        (reeActualGmDeckTargetIso hn).inv := by
    rw [← Category.assoc, ← reeActualGmDeckMap_comparison hn]
    simp
  rw [he]
  infer_instance

theorem reeActualGmProetale_coversTop {n : ℕ} (hn : 1 ≤ n) :
    (ProEt.topology (actualGm n)).CoversTop (fun _ : Unit => reeActualGmProetaleObject hn) := by
  haveI : Surjective (reeActualMarkedGmCover hn) := inferInstanceAs
    (Surjective (reeFreeCover n ≫ (reeGmMarkedNormalization hn).openIso.hom))
  haveI : Etale (reeActualGmProetaleObject hn).hom :=
    inferInstanceAs (Etale (reeActualMarkedGmCover hn))
  haveI : Surjective (reeActualGmProetaleObject hn).hom :=
    inferInstanceAs (Surjective (reeActualMarkedGmCover hn))
  exact proetale_etale_surjective_coversTop _

end Ree.RationalEquationField
