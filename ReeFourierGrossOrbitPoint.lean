/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossSignedTower
import ReeFourierGrossMarked
import Ree.OriginalOrbitBranchCompletedReciprocalCoordinate
import Ree.OriginalOrbitBranchMarkedGmNormalization

/-! On the branch-zero orbit-sum line, the pointed Laurent evaluation is
the signed chart parameter. -/

noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Polynomial
open Ree.FourierGrossStalk
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private abbrev k (n : ℕ) := LaurentTower.Constants n
private abbrev L (n : ℕ) := reeLaurentClosure n
private abbrev E (n : ℕ) := LaurentTower.Extension n
private abbrev B (n : ℕ) := LaurentTower.Base n

/-- The scalar structure is the one transported through the nested
Laurent equation field and its algebraic closure. -/
abbrev signedChartLaurentConstants (n : ℕ) : Algebra (k n) (L n) :=
  ((reeEquationToLaurentClosure n).comp (algebraMap (k n) (embeddedField n))).toAlgebra

def reeOrbitBranchLaurentPoint {n : ℕ} (hn : 1 ≤ n) :
    Spec (.of (L n)) ⟶ actualGm n :=
  reeLaurentFreePoint n ≫ originalOrbitBranchMarkedCover hn

def signedChartLaurentUnit {n : ℕ} (hn : 1 ≤ n) : (L n)ˣ :=
  Units.mk0 (signedChartTowerInLaurentClosure hn (LaurentTower.originalClusterS n))
    ((_root_.map_ne_zero (signedChartTowerInLaurentClosure hn)).2
      (mul_ne_zero (LaurentTower.originalClusterNativeDelta_ne_zero n) (LaurentTower.pole_ne_zero n)))

private theorem signedChartLaurentUnit_power {n : ℕ} (hn : 1 ≤ n) :
    ((signedChartLaurentUnit hn : L n) ^ (q n - 1)) =
      algebraMap (E n) (L n) (algebraMap (B n) (E n) (originalBranchLaurentParameter hn)) := by
  change (algebraMap (E n) (L n) (signedChartCompletedTower hn (LaurentTower.originalClusterS n))) ^
      (q n - 1) = _
  rw [← map_pow, signedChartCompletedTower_input]

private theorem standardGmPoint_affine (n : ℕ) {Ω : Type} [Field Ω]
    (f : LaurentPolynomial (k n) →+* Ω) :
    Spec.map (CommRingCat.ofHom f) ≫ baseStandardGmImmersion n =
      Spec.map (CommRingCat.ofHom (f.comp Polynomial.toLaurent)) ≫ affineBaseToGlued n := by
  let e := baseOverlapLaurentEquiv n
  have he : e.toRingHom.comp (algebraMap (PolynomialBase n) (overlapBase n)) =
      (Polynomial.toLaurent : PolynomialBase n →+* LaurentPolynomial (k n)) := by
    apply RingHom.ext
    exact e.commutes
  change Spec.map (CommRingCat.ofHom f) ≫
    (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (overlapBase n))) ≫
        affineBaseToGlued n) = _
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

/-- This equality is for the normalized equation cover at its Laurent
geometric point. The chart uses its very same parameter. -/
theorem reeOrbitBranchLaurentPoint_eq {n : ℕ} (hn : 1 ≤ n) :
    letI := signedChartLaurentConstants n
    reeOrbitBranchLaurentPoint hn = markedScaledPoint n (-1) (signedChartLaurentUnit hn) := by
  letI := signedChartLaurentConstants n
  let f := LaurentPolynomial.eval₂ (algebraMap (k n) (L n)) ((signedChartLaurentUnit hn) ^ (q n - 1))
  have hr : markedScaledPoint n (-1) (signedChartLaurentUnit hn) =
      Spec.map (CommRingCat.ofHom f) := by
    unfold markedScaledPoint f
    simp only [neg_neg, map_one, one_mul]
  rw [hr]
  letI : IsOpenImmersion (baseStandardGmImmersion n) := by
    unfold baseStandardGmImmersion
    infer_instance
  apply (cancel_mono (baseStandardGmImmersion n)).mp
  rw [standardGmPoint_affine]
  have hbase : reeQuotientGenericMap n =
      Spec.map (CommRingCat.ofHom (reeQuotientFieldEmbedding n).toRingHom) ≫ baseGenericPoint n := by
    rw [baseGenericPoint_chart, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hActual : reeOrbitBranchLaurentPoint hn ≫ baseStandardGmImmersion n =
      Spec.map (CommRingCat.ofHom (reeEquationToLaurentClosure n)) ≫
        (reeQuotientGenericMap n ≫ (originalOrbitBranchNormalizedCurve hn).hom) := by
    rw [reeOrbitBranchLaurentPoint, Category.assoc, originalOrbitBranchMarkedCover_full,
      ← Category.assoc, reeLaurentFreePoint, reeFreeFieldPoint_fac]
    unfold reeFreeFieldCurvePoint
    rw [Category.assoc, ← Category.assoc (equationGenericPoint n), reeQuotientCurve_generic]
  rw [hActual, hbase, Category.assoc (Spec.map _), originalOrbitBranchNormalizedCurve_generic,
    baseGenericPoint_chart]
  let d := reeEquationToLaurentClosure n
  let b := (reeQuotientFieldEmbedding n).toRingHom
  let c := originalOrbitBranchNormalizedBaseHom hn
  have h : (d.comp (b.comp c)).comp (algebraMap (PolynomialBase n) (Base n)) =
      f.comp Polynomial.toLaurent := by
    apply Polynomial.ringHom_ext
    · intro z
      change d (b (c (algebraMap (PolynomialBase n) (Base n) (C z)))) =
        f (Polynomial.toLaurent (C z))
      rw [Polynomial.toLaurent_C]
      have hc : c (algebraMap (PolynomialBase n) (Base n) (C z)) =
          algebraMap (k n) (Base n) z := by
        change (originalReeOrbitSumCoordinateChange n)
          ((baseCoordinateTranslation n (-originalOrbitTameValue hn))
            (algebraMap (k n) (Base n) z)) = _
        rw [AlgEquiv.commutes, AlgEquiv.commutes]
      rw [hc]
      have hd : d (algebraMap (k n) (embeddedField n) z) = algebraMap (k n) (L n) z := rfl
      exact (congrArg d ((reeQuotientFieldEmbedding n).commutes z)).trans
        (hd.trans (LaurentPolynomial.eval₂_C _ _ z).symm)
    · change d (b (c (algebraMap (PolynomialBase n) (Base n) X))) = f (Polynomial.toLaurent X)
      rw [RatFunc.algebraMap_X, Polynomial.toLaurent_X]
      have hf : f (LaurentPolynomial.T 1) = ((signedChartLaurentUnit hn : L n) ^ (q n - 1)) := by
        change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (1 : ℕ)) = _
        rw [LaurentPolynomial.eval₂_T_n, pow_one, Units.val_pow_eq_pow_val]
      rw [hf, signedChartLaurentUnit_power]
      exact (congrArg d (originalOrbitBranchNormalizedBaseHom_X hn)).trans
        (congrArg (algebraMap (E n) (L n)) (originalBranchLaurentParameter_originalMap hn).symm)
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc] at *
  rw [← h]

/-- The radicial geometric point of the Fourier sheaf is the image of
the branch-zero pointed line. -/
theorem reeOrbitBranchLaurentPoint_toFourier {n : ℕ} (hn : 1 ≤ n) : 
    letI := signedChartLaurentConstants n
    reeOrbitBranchLaurentPoint hn ≫ grossToFourierParameter n (-1) =
      descendedPoint (F := k n) n (signedChartLaurentUnit hn) := by
  letI := signedChartLaurentConstants n
  rw [reeOrbitBranchLaurentPoint_eq hn]
  exact markedScaledPoint_toFourier n (-1) (signedChartLaurentUnit hn)

end Ree.RationalEquationField
