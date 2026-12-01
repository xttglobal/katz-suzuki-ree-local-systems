/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierCubicFactorNativeSchemeProjection

/-! The original quadratic-times-cubic product deck sign agrees with
reflection on the constructed Laurent coefficient curve. Both factor
projections are used; no action is defined by transport. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem originalLocalFourierLaurentNativeReflection_base (n : ℕ) (s : Kˣ) :
    Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierLaurentCubicReflection n (s : K))) ≫
      primeASCoverMap 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) =
    primeASCoverMap 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) ≫
      Spec.map (CommRingCat.ofHom (laurentCoordinateScale (-1 : Kˣ))) := by
  change Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierLaurentCubicReflection n (s : K))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial K)
        (PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K)))))) =
    Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial K)
      (PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K)))))) ≫
      Spec.map (CommRingCat.ofHom (laurentCoordinateScale (-1 : Kˣ)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact InfinityChart.originalFourierLaurentCubicReflection_base n (s : K) x

theorem originalLocalFourierProductLaurentCubicIso_nativeSign (n : ℕ) (s : Kˣ) :
    Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierLaurentCubicReflection n (s : K))) ≫
      (originalLocalFourierProductLaurentCubicIso n s).hom =
    (originalLocalFourierProductLaurentCubicIso n s).hom ≫
      (originalLocalFourierProductCoverAction n s (-1, 1)).inv.left := by
  let U := quadraticKummerProetaleObject (laurentConstantUnit s * multiplicativeCoordinate K)
  let V := primeASProetaleObject 3 (Polynomial.toLaurent (descentPhase n (s : K)))
  let E := originalLocalFourierProductLaurentCubicIso n s
  let R := Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierLaurentCubicReflection n (s : K)))
  let D := (originalLocalFourierProductCoverAction n s (-1, 1)).inv.left
  let p := proetaleProdIsoPullback U V
  have hd1 : D ≫ (prod.fst : U ⨯ V ⟶ U).left =
      (prod.fst : U ⨯ V ⟶ U).left ≫
        Spec.map (CommRingCat.ofHom (quadraticKummerDeck
          (↑(laurentConstantUnit s * multiplicativeCoordinate K) : LaurentPolynomial K) (-1)).toRingHom) := by
    have h := congrArg (fun f => f.left) (productTorsorDeckAction_fst
      (quadraticKummerProetaleAction (laurentConstantUnit s * multiplicativeCoordinate K))
      (primeASProetaleAction 3 (Polynomial.toLaurent (descentPhase n (s : K)))) (-1, 1))
    exact h
  have hd2 : D ≫ (prod.snd : U ⨯ V ⟶ V).left = (prod.snd : U ⨯ V ⟶ V).left := by
    have h := congrArg (fun f => f.left) (productTorsorDeckAction_snd
      (quadraticKummerProetaleAction (laurentConstantUnit s * multiplicativeCoordinate K))
      (primeASProetaleAction 3 (Polynomial.toLaurent (descentPhase n (s : K)))) (-1, 1))
    rw [map_one] at h
    exact h.trans (Category.comp_id _)
  have hp : E.hom ≫ (prod.fst : U ⨯ V ⟶ U).left =
      primeASCoverMap 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) ≫
        (originalLocalFourierQuadraticLaurentCoverIso s).hom :=
    originalLocalFourierProductLaurentCubicDeck_fst n s
  have hf : (R ≫ E.hom) ≫ (prod.fst : U ⨯ V ⟶ U).left =
      (E.hom ≫ D) ≫ (prod.fst : U ⨯ V ⟶ U).left := by
    rw [Category.assoc, originalLocalFourierProductLaurentCubicDeck_fst]
    rw [← Category.assoc, originalLocalFourierLaurentNativeReflection_base,
      Category.assoc, originalLocalFourierQuadraticLaurentCoverIso_reflection]
    rw [Category.assoc, hd1]
    exact (congrArg (fun q => q ≫ Spec.map (CommRingCat.ofHom (quadraticKummerDeck
      (↑(laurentConstantUnit s * multiplicativeCoordinate K) : LaurentPolynomial K)
      (-1)).toRingHom)) hp.symm).trans (Category.assoc _ _ _)
  have hg : (R ≫ E.hom) ≫ (prod.snd : U ⨯ V ⟶ V).left =
      (E.hom ≫ D) ≫ (prod.snd : U ⨯ V ⟶ V).left := by
    rw [Category.assoc, originalLocalFourierProductLaurentCubicDeck_snd,
      originalLocalFourierCubicFactorNativeScheme_projection]
    rw [originalLocalFourierCubicFactorNativeScheme_reflection, Category.assoc, hd2]
    exact (originalLocalFourierProductLaurentCubicDeck_snd n s).trans
      (originalLocalFourierCubicFactorNativeScheme_projection n s) |>.symm
  apply (cancel_mono p.hom).mp
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => (R ≫ E.hom) ≫ f)
        (proetaleProdIsoPullback_hom_fst U V)).trans
        (hf.trans ((congrArg (fun f => (E.hom ≫ D) ≫ f)
          (proetaleProdIsoPullback_hom_fst U V).symm).trans
          (Category.assoc _ _ _).symm)))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => (R ≫ E.hom) ≫ f)
        (proetaleProdIsoPullback_hom_snd U V)).trans
        (hg.trans ((congrArg (fun f => (E.hom ≫ D) ≫ f)
          (proetaleProdIsoPullback_hom_snd U V).symm).trans
          (Category.assoc _ _ _).symm)))

end Ree
