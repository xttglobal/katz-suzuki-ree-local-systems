/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierQuadraticLaurentCover
public import Ree.OriginalLocalFourierLaurentCubicReflection

/-! The coordinate W=x²/s identifies the original quadratic torsor sign
deck with the x↦−x Laurent scheme map. Both ring and scheme squares are
proved from their displayed universal-root maps. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem actualLaurentSign_T :
    laurentCoordinateScale (-1 : Kˣ) (LaurentPolynomial.T 1) =
      -(LaurentPolynomial.T 1 : LaurentPolynomial K) := by
  simp only [laurentCoordinateScale, LaurentPolynomial.eval₂_T, zpow_one, Units.val_mul]
  change LaurentPolynomial.C (-1 : K) * LaurentPolynomial.T 1 = _
  rw [map_neg, map_one, neg_one_mul]

theorem originalLocalFourierQuadraticLaurentMap_sign (s : Kˣ) :
    (laurentCoordinateScale (-1 : Kˣ)).comp (originalLocalFourierQuadraticLaurentMap s) =
      originalLocalFourierQuadraticLaurentMap s := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent]
    change laurentCoordinateScale (-1 : Kˣ)
        (originalLocalFourierQuadraticLaurentMap s (Polynomial.toLaurent (C a))) =
      originalLocalFourierQuadraticLaurentMap s (Polynomial.toLaurent (C a))
    rw [Polynomial.toLaurent_C, originalLocalFourierQuadraticLaurentMap_C]
    simp only [laurentCoordinateScale, LaurentPolynomial.eval₂_C]
  · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent]
    change laurentCoordinateScale (-1 : Kˣ)
        (originalLocalFourierQuadraticLaurentMap s (Polynomial.toLaurent X)) =
      originalLocalFourierQuadraticLaurentMap s (Polynomial.toLaurent X)
    rw [Polynomial.toLaurent_X, originalLocalFourierQuadraticLaurentMap_T,
      map_mul, map_pow, actualLaurentSign_T, neg_sq]
    have hc : laurentCoordinateScale (-1 : Kˣ) (LaurentPolynomial.C (↑s⁻¹ : K)) =
        LaurentPolynomial.C (↑s⁻¹ : K) := by
      simp only [laurentCoordinateScale, LaurentPolynomial.eval₂_C]
    rw [hc]

private theorem actualQuadraticLaurentEquiv_of (s : Kˣ) (p : LaurentPolynomial K) :
    originalLocalFourierQuadraticLaurentEquiv s
        (algebraMap (LaurentPolynomial K) (OriginalLocalFourierQuadraticLaurentAlgebra s) p) =
      originalLocalFourierQuadraticLaurentMap s p := by
  change originalLocalFourierQuadraticLaurentForward s
      (algebraMap (LaurentPolynomial K) (OriginalLocalFourierQuadraticLaurentAlgebra s) p) = _
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ p

theorem originalLocalFourierQuadraticLaurentEquiv_reflection (s : Kˣ) :
    (originalLocalFourierQuadraticLaurentEquiv s).toRingHom.comp
        (quadraticKummerDeck
          (↑(laurentConstantUnit s * multiplicativeCoordinate K) : LaurentPolynomial K)
          (-1)).toRingHom =
      (laurentCoordinateScale (-1 : Kˣ)).comp
        (originalLocalFourierQuadraticLaurentEquiv s).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change originalLocalFourierQuadraticLaurentEquiv s
        (quadraticKummerDeck
          (↑(laurentConstantUnit s * multiplicativeCoordinate K) : LaurentPolynomial K)
          (-1) (algebraMap (LaurentPolynomial K) _ p)) =
      laurentCoordinateScale (-1 : Kˣ)
        (originalLocalFourierQuadraticLaurentEquiv s (algebraMap (LaurentPolynomial K) _ p))
    rw [AlgHom.commutes, actualQuadraticLaurentEquiv_of]
    exact (RingHom.congr_fun (originalLocalFourierQuadraticLaurentMap_sign s) p).symm
  · change originalLocalFourierQuadraticLaurentEquiv s
        (quadraticKummerDeck
          (↑(laurentConstantUnit s * multiplicativeCoordinate K) : LaurentPolynomial K)
          (-1) (quadraticKummerGenerator _)) =
      laurentCoordinateScale (-1 : Kˣ)
        (originalLocalFourierQuadraticLaurentEquiv s (quadraticKummerGenerator _))
    have hd : quadraticKummerDeck
        (↑(laurentConstantUnit s * multiplicativeCoordinate K) : LaurentPolynomial K)
        (-1) (quadraticKummerGenerator _) = -quadraticKummerGenerator _ := by
      rw [quadraticKummerDeck_generator]
      norm_num
    rw [hd]
    change originalLocalFourierQuadraticLaurentEquiv s
        (-quadraticKummerGenerator _) =
      laurentCoordinateScale (-1 : Kˣ)
        (originalLocalFourierQuadraticLaurentEquiv s (quadraticKummerGenerator _))
    rw [map_neg]
    change -(originalLocalFourierQuadraticLaurentForward s (quadraticKummerGenerator _)) =
      laurentCoordinateScale (-1 : Kˣ)
        (originalLocalFourierQuadraticLaurentForward s (quadraticKummerGenerator _))
    rw [originalLocalFourierQuadraticLaurentForward_root, actualLaurentSign_T]

theorem originalLocalFourierQuadraticLaurentCoverIso_reflection (s : Kˣ) :
    Spec.map (CommRingCat.ofHom (laurentCoordinateScale (-1 : Kˣ))) ≫
        (originalLocalFourierQuadraticLaurentCoverIso s).hom =
      (originalLocalFourierQuadraticLaurentCoverIso s).hom ≫
        Spec.map (CommRingCat.ofHom
          (quadraticKummerDeck
            (↑(laurentConstantUnit s * multiplicativeCoordinate K) : LaurentPolynomial K)
            (-1)).toRingHom) := by
  change Spec.map (CommRingCat.ofHom (laurentCoordinateScale (-1 : Kˣ))) ≫
      Spec.map (CommRingCat.ofHom (originalLocalFourierQuadraticLaurentEquiv s).toRingHom) =
    Spec.map (CommRingCat.ofHom (originalLocalFourierQuadraticLaurentEquiv s).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (quadraticKummerDeck
          (↑(laurentConstantUnit s * multiplicativeCoordinate K) : LaurentPolynomial K)
          (-1)).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f : OriginalLocalFourierQuadraticLaurentAlgebra s →+* LaurentPolynomial K =>
    Spec.map (CommRingCat.ofHom f)) (originalLocalFourierQuadraticLaurentEquiv_reflection s).symm

end Ree
