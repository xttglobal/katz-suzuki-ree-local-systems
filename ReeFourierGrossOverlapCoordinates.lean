/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossProjection
import ReeFourierGrossCubic

/-! Both local product roots on the very same affine overlap. Their images
are the quadratic and cubic coordinates, before the Kummer power gauge. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial
open Ree.InfinityChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {K : Type} [Field K] [CharP K 3] (n : ℕ) (s : Kˣ)

abbrev overlapQuadraticRingMap :
    OriginalLocalFourierQuadraticLaurentAlgebra s →+* OverlapAlgebra n (s : K) :=
  (algebraMap (LaurentPolynomial K) (OverlapAlgebra n (s : K))).comp
    ((LaurentPolynomial.invert (R := K)).toRingHom.comp (originalLocalFourierQuadraticLaurentForward s).toRingHom)

abbrev overlapCubicRingMap :
    PrimeASAlgebra 3 (localAS n s) →+* OverlapAlgebra n (s : K) :=
  (originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)).toRingHom.comp
    (originalLocalFourierCubicFactorNativeRingMap n s)

theorem overlapQuadraticRingMap_root :
    overlapQuadraticRingMap n s
      (quadraticKummerGenerator (↑(localQ s) : LaurentPolynomial K)) =
      affineToOverlapAlg n (s : K) (quadraticLocalCurveX n (s : K)) := by
  change algebraMap (LaurentPolynomial K) (OverlapAlgebra n (s : K))
    (LaurentPolynomial.invert (originalLocalFourierQuadraticLaurentForward s
      (quadraticKummerGenerator (↑(localQ s) : LaurentPolynomial K)))) = _
  rw [originalLocalFourierQuadraticLaurentForward_root, LaurentPolynomial.invert_T,
    affineToOverlapAlg_X]

theorem overlapCubicRingMap_root :
    overlapCubicRingMap n s (primeASGenerator 3 (localAS n s)) =
      affineToOverlapAlg n (s : K) (quadraticLocalCurveY n (s : K)) := by
  change originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)
    (originalLocalFourierCubicFactorNativeRingMap n s (primeASGenerator 3 (localAS n s))) = _
  rw [originalLocalFourierCubicFactorNativeRingMap_root, originalFourierLaurentCubicOpenAlgebraEquiv_generator,
    affineToOverlapAlg_Y]

private theorem transportFromOverlap {V W X Y : Scheme}
    (a : W ≅ V) (b : W ≅ X) (π : V ⟶ Y) (f : W ⟶ Y) (g : X ⟶ Y)
    (h₁ : a.hom ≫ π = f) (h₂ : b.inv ≫ f = g) :
    (a.inv ≫ b.hom) ≫ g = π := by
  rw [← h₂, Category.assoc, Iso.hom_inv_id_assoc, ← h₁, Iso.inv_hom_id_assoc]

theorem overlapQuadratic_projection :
    (originalLocalFourierProductProperCommonOpenIso n s).hom ≫
      Spec.map (CommRingCat.ofHom (overlapQuadraticRingMap n s)) =
        (prod.fst : localQCover s ⨯ localYCover n s ⟶ localQCover s).left := by
  let a := originalLocalFourierProductLaurentCubicIso n s
  let b := originalFourierLaurentCubicOpenIso n (s : K)
  let f := primeASCoverMap 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) ≫
    (originalLocalFourierQuadraticLaurentCoverIso s).hom
  apply transportFromOverlap a b _ f _ (originalLocalFourierProductLaurentCubicDeck_fst n s)
  change Spec.map (CommRingCat.ofHom (originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial K)
        (PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K)))))) ≫
        Spec.map (CommRingCat.ofHom (originalLocalFourierQuadraticLaurentForward s).toRingHom)) = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact originalFourierLaurentCubicOpenAlgebraEquiv_base n (s : K)
    (originalLocalFourierQuadraticLaurentForward s x)

theorem overlapCubic_projection :
    (originalLocalFourierProductProperCommonOpenIso n s).hom ≫
      Spec.map (CommRingCat.ofHom (overlapCubicRingMap n s)) =
        (prod.snd : localQCover s ⨯ localYCover n s ⟶ localYCover n s).left := by
  let a := originalLocalFourierProductLaurentCubicIso n s
  let b := originalFourierLaurentCubicOpenIso n (s : K)
  let f := Spec.map (CommRingCat.ofHom (originalLocalFourierCubicFactorNativeRingMap n s))
  have ht := (originalLocalFourierProductLaurentCubicDeck_snd n s).trans
    (originalLocalFourierCubicFactorNativeScheme_projection n s)
  apply transportFromOverlap a b _ f _ ht
  change Spec.map (CommRingCat.ofHom (originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (originalLocalFourierCubicFactorNativeRingMap n s)) = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, overlapCubicRingMap]

end Ree.FourierGrossStalk
