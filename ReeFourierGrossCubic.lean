/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossOpenProjection
import Ree.OriginalLocalFourierCubicFactorNativeSchemeProjection
import Ree.ReeCurveDeckAction

/-! The cubic coordinate of the original product cover and the compact
chart give the same deck translation on the common multiplicative open. -/

noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open InfinityChart
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000

private theorem spec_commuting {A B C D : Type} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] (f : A →+* B) (g : B →+* D) (h : A →+* C) (i : C →+* D)
    (eq : g.comp f = i.comp h) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom h) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, eq]

variable {K : Type} [Field K] [CharP K 3] (n : ℕ) (s : Kˣ)
private abbrev f := Polynomial.toLaurent (descentPhase n (s : K))
private abbrev b := Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))

private theorem cubicFactor_deck (d : Multiplicative (ZMod 3)) :
    primeASCoverTranslation 3 (b n s) d ≫
        Spec.map (CommRingCat.ofHom (originalLocalFourierCubicFactorNativeRingMap n s)) =
      Spec.map (CommRingCat.ofHom (originalLocalFourierCubicFactorNativeRingMap n s)) ≫
        primeASCoverTranslation 3 (f n s) d := by
  let H := originalLocalFourierCubicFactorNativeRingMap n s
  let S := primeASDeckAction 3 (f n s) d
  let T := primeASDeckAction 3 (b n s) d
  have eq : T.toRingHom.comp H = H.comp S.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      change T (H (algebraMap (LaurentPolynomial K) _ x)) = H (S (algebraMap (LaurentPolynomial K) _ x))
      rw [S.commutes, show H (algebraMap (LaurentPolynomial K) _ x) = _ from
        originalLocalFourierCubicFactorNativeRingMap_base n s x, T.commutes]
    · change primeASDeckEquiv 3 (b n s) d.toAdd (H (primeASGenerator 3 (f n s))) =
        H (primeASDeckEquiv 3 (f n s) d.toAdd (primeASGenerator 3 (f n s)))
      change _ = originalLocalFourierCubicFactorNativeRingMap n s _
      rw [show H (primeASGenerator 3 (f n s)) = _ from originalLocalFourierCubicFactorNativeRingMap_root n s,
        primeASDeckEquiv_generator, primeASDeckEquiv_generator, map_add,
        originalLocalFourierCubicFactorNativeRingMap_root, originalLocalFourierCubicFactorNativeRingMap_base]
      congr 1
      rw [← ZMod.natCast_zmod_val d.toAdd]
      simp only [map_natCast]
  change Spec.map (CommRingCat.ofHom T.toRingHom) ≫ Spec.map (CommRingCat.ofHom H) =
    Spec.map (CommRingCat.ofHom H) ≫ Spec.map (CommRingCat.ofHom S.toRingHom)
  exact spec_commuting H T.toRingHom S.toRingHom H eq

private theorem laurentProduct_cubic (d : Multiplicative (ZMod 3)) :
    primeASCoverTranslation 3 (b n s) d ≫ (originalLocalFourierProductLaurentCubicIso n s).hom =
      (originalLocalFourierProductLaurentCubicIso n s).hom ≫
        (originalLocalFourierProductCoverAction n s (1, d)).inv.left := by
  let U := quadraticKummerProetaleObject (laurentConstantUnit s * multiplicativeCoordinate K)
  let V := primeASProetaleObject 3 (f n s)
  let E := originalLocalFourierProductLaurentCubicIso n s
  let R := primeASCoverTranslation 3 (b n s) d
  let D := (originalLocalFourierProductCoverAction n s (1, d)).inv.left
  let p := proetaleProdIsoPullback U V
  have d₁ : D ≫ (prod.fst : U ⨯ V ⟶ U).left = (prod.fst : U ⨯ V ⟶ U).left := by
    have h := congrArg (fun f => f.left) (productTorsorDeckAction_fst
      (quadraticKummerProetaleAction (laurentConstantUnit s * multiplicativeCoordinate K))
      (primeASProetaleAction 3 (f n s)) (1, d))
    rw [map_one] at h
    exact h.trans (Category.comp_id _)
  have d₂ : D ≫ (prod.snd : U ⨯ V ⟶ V).left =
      (prod.snd : U ⨯ V ⟶ V).left ≫ primeASCoverTranslation 3 (f n s) d :=
    congrArg (fun f => f.left) (productTorsorDeckAction_snd
      (quadraticKummerProetaleAction (laurentConstantUnit s * multiplicativeCoordinate K))
      (primeASProetaleAction 3 (f n s)) (1, d))
  have h₁ : (R ≫ E.hom) ≫ (prod.fst : U ⨯ V ⟶ U).left =
      (E.hom ≫ D) ≫ (prod.fst : U ⨯ V ⟶ U).left := by
    have hE : E.hom ≫ (prod.fst : U ⨯ V ⟶ U).left =
        primeASCoverMap 3 (b n s) ≫ (originalLocalFourierQuadraticLaurentCoverIso s).hom :=
      originalLocalFourierProductLaurentCubicDeck_fst n s
    simp only [Category.assoc, d₁, hE]
    rw [← Category.assoc, primeASCoverTranslation_over]
  have h₂ : (R ≫ E.hom) ≫ (prod.snd : U ⨯ V ⟶ V).left =
      (E.hom ≫ D) ≫ (prod.snd : U ⨯ V ⟶ V).left := by
    have hE : E.hom ≫ (prod.snd : U ⨯ V ⟶ V).left =
        Spec.map (CommRingCat.ofHom (originalLocalFourierCubicFactorNativeRingMap n s)) :=
      (originalLocalFourierProductLaurentCubicDeck_snd n s).trans
        (originalLocalFourierCubicFactorNativeScheme_projection n s)
    rw [Category.assoc, hE, Category.assoc, d₂, ← Category.assoc, hE]
    exact cubicFactor_deck n s d
  apply (cancel_mono p.hom).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc, p, proetaleProdIsoPullback_hom_fst] using h₁
  · simpa only [Category.assoc, p, proetaleProdIsoPullback_hom_snd] using h₂

theorem fourierGrossCommonOpen_cubic (d : Multiplicative (ZMod 3)) :
    (originalLocalFourierProductCoverAction n s (1, d)).inv.left ≫
      (originalLocalFourierProductProperCommonOpenIso n s).hom =
    (originalLocalFourierProductProperCommonOpenIso n s).hom ≫
      primeASCoverTranslation 3 (oppositePhase n (s : K)) d := by
  let A := originalLocalFourierProductLaurentCubicIso n s
  let B := originalFourierLaurentCubicOpenIso n (s : K)
  let R := primeASCoverTranslation 3 (b n s) d
  let D := (originalLocalFourierProductCoverAction n s (1, d)).inv.left
  let S := primeASCoverTranslation 3 (oppositePhase n (s : K)) d
  have ha : D ≫ A.inv = A.inv ≫ R := by
    apply (cancel_mono A.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [laurentProduct_cubic n s d, Iso.inv_hom_id_assoc]
  have hb : R ≫ B.hom = B.hom ≫ S := by
    have h : S ≫ B.inv = B.inv ≫ R := by
      change Spec.map (CommRingCat.ofHom (primeASDeckAction 3 (oppositePhase n (s : K)) d).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)).toRingHom) =
        Spec.map (CommRingCat.ofHom (originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (primeASDeckAction 3 (b n s) d).toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact (originalFourierLaurentCubicOpenAlgebraEquiv_cubic n (s : K) d).symm
    apply (cancel_mono B.inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, h, Iso.hom_inv_id_assoc]
  change D ≫ (A.inv ≫ B.hom) = (A.inv ≫ B.hom) ≫ S
  rw [← Category.assoc, ha, Category.assoc, hb, Category.assoc]

theorem fourierGrossOverlap_cubic_affine (d : Multiplicative (ZMod 3)) :
    primeASCoverTranslation 3 (oppositePhase n (s : K)) d ≫ toAffine n (s : K) =
      toAffine n (s : K) ≫ (specIso (quadraticLocalCurveCubicAction n (s : K) d)).hom := by
  let T := (primeASDeckAction 3 (oppositePhase n (s : K)) d).restrictScalars K
  let S := quadraticLocalCurveCubicAction n (s : K) d
  let i := affineToOverlapAlg n (s : K)
  have h : T.toAlgHom.comp i = i.comp S.toAlgHom := by
    apply quadraticLocalCurve_hom_ext n (s : K)
    · change T (i (quadraticLocalCurveX n (s : K))) = i (S (quadraticLocalCurveX n (s : K)))
      rw [show S (quadraticLocalCurveX n (s : K)) = _ from quadraticLocalCurveCubicAction_X n (s : K) d,
        show i (quadraticLocalCurveX n (s : K)) = _ from affineToOverlapAlg_X n (s : K)]
      exact (primeASDeckAction 3 (oppositePhase n (s : K)) d).commutes _
    · change T (i (quadraticLocalCurveY n (s : K))) = i (S (quadraticLocalCurveY n (s : K)))
      rw [show S (quadraticLocalCurveY n (s : K)) = _ from quadraticLocalCurveCubicAction_Y n (s : K) d,
        map_add, show i (quadraticLocalCurveY n (s : K)) = _ from affineToOverlapAlg_Y n (s : K),
        i.commutes]
      change primeASDeckEquiv 3 (oppositePhase n (s : K)) d.toAdd
        (primeASGenerator 3 (oppositePhase n (s : K))) = _
      rw [primeASDeckEquiv_generator]
      congr 1
  change Spec.map (CommRingCat.ofHom T.toRingHom) ≫ Spec.map (CommRingCat.ofHom i.toRingHom) =
    Spec.map (CommRingCat.ofHom i.toRingHom) ≫ Spec.map (CommRingCat.ofHom S.toRingHom)
  exact spec_commuting i.toRingHom T.toRingHom S.toRingHom i.toRingHom
    (congrArg AlgHom.toRingHom h)

end Ree
