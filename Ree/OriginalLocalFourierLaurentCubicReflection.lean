/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierLaurentCubicOpen
public import Ree.ReeFullTensorDescent
public import Ree.ReeOverlapDeck

/-! The Laurent coefficient curve of the original quadratic phase has
the same reflection as the proper curve common open. The comparison
retains x=u⁻¹ and fixes the cubic universal root. -/

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem originalFourierLaurentSign_quadraticPhase (n : ℕ) (s : K) :
    laurentCoordinateScale (-1 : Kˣ)
      (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) =
      Polynomial.toLaurent (quadraticLocalCubicPhase n s) := by
  rw [laurentCoordinateScale_toLaurent]
  have h : (C ((-1 : Kˣ) : K) * X : K[X]) = -X := by simp
  rw [h, quadraticLocalCubicPhase_even]

def originalFourierLaurentCubicReflection (n : ℕ) (s : K) :
    PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) →+*
      PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) :=
  AdjoinRoot.map (laurentCoordinateScale (-1 : Kˣ))
    (primeASPolynomial 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)))
    (primeASPolynomial 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s))) (by
      have hp : (primeASPolynomial 3
          (Polynomial.toLaurent (quadraticLocalCubicPhase n s))).map
            (laurentCoordinateScale (-1 : Kˣ)) =
          primeASPolynomial 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) := by
        simp only [primeASPolynomial, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C]
        rw [originalFourierLaurentSign_quadraticPhase]
      simpa only [hp] using
        (dvd_refl (primeASPolynomial 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)))))

theorem originalFourierLaurentCubicReflection_base (n : ℕ) (s : K) (p : LaurentPolynomial K) :
    originalFourierLaurentCubicReflection n s
      (algebraMap (LaurentPolynomial K)
        (PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s))) p) =
    algebraMap (LaurentPolynomial K)
      (PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)))
        (laurentCoordinateScale (-1 : Kˣ) p) := by
  simp only [originalFourierLaurentCubicReflection, AdjoinRoot.algebraMap_eq, AdjoinRoot.map_of]

theorem originalFourierLaurentCubicReflection_generator (n : ℕ) (s : K) :
    originalFourierLaurentCubicReflection n s
      (primeASGenerator 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s))) =
      primeASGenerator 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) := by
  simp only [originalFourierLaurentCubicReflection, primeASGenerator, AdjoinRoot.map_root]

theorem originalProperOverlapReflection_TnegOne (n : ℕ) (s : K) (hs : s ≠ 0) :
    overlapReflection n s hs (algebraMap (LaurentPolynomial K) (OverlapAlgebra n s)
      (LaurentPolynomial.T (-1))) =
    -algebraMap (LaurentPolynomial K) (OverlapAlgebra n s) (LaurentPolynomial.T (-1)) := by
  have h := AlgHom.congr_fun (overlapReflection_affine n s hs) (quadraticLocalCurveX n s)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, affineToOverlapAlg_X,
    quadraticLocalCurveReflection_X, map_neg] using h

theorem originalProperOverlapReflection_cubicRoot (n : ℕ) (s : K) (hs : s ≠ 0) :
    overlapReflection n s hs (primeASGenerator 3 (oppositePhase n s)) =
      primeASGenerator 3 (oppositePhase n s) := by
  have h := AlgHom.congr_fun (overlapReflection_affine n s hs) (quadraticLocalCurveY n s)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, affineToOverlapAlg_Y,
    quadraticLocalCurveReflection_Y] using h

theorem originalFourierLaurentCubicOpenAlgebraEquiv_reflection
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    (originalFourierLaurentCubicOpenAlgebraEquiv n s).toRingHom.comp
        (originalFourierLaurentCubicReflection n s) =
      (overlapReflection n s hs).toRingHom.comp
        (originalFourierLaurentCubicOpenAlgebraEquiv n s).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_C]
      change originalFourierLaurentCubicOpenAlgebraEquiv n s
          (originalFourierLaurentCubicReflection n s
            (algebraMap (LaurentPolynomial K) _ (LaurentPolynomial.C a))) =
        overlapReflection n s hs
          (originalFourierLaurentCubicOpenAlgebraEquiv n s
            (algebraMap (LaurentPolynomial K) _ (LaurentPolynomial.C a)))
      rw [originalFourierLaurentCubicReflection_base,
        originalFourierLaurentCubicOpenAlgebraEquiv_base,
        originalFourierLaurentCubicOpenAlgebraEquiv_base]
      simp only [laurentCoordinateScale, LaurentPolynomial.eval₂_C, LaurentPolynomial.invert_C]
      change algebraMap K (OverlapAlgebra n s) a =
        overlapReflection n s hs (algebraMap K (OverlapAlgebra n s) a)
      exact (overlapReflection n s hs).commutes a |>.symm
    · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_X]
      change originalFourierLaurentCubicOpenAlgebraEquiv n s
          (originalFourierLaurentCubicReflection n s
            (algebraMap (LaurentPolynomial K) _ (LaurentPolynomial.T 1))) =
        overlapReflection n s hs
          (originalFourierLaurentCubicOpenAlgebraEquiv n s
            (algebraMap (LaurentPolynomial K) _ (LaurentPolynomial.T 1)))
      rw [originalFourierLaurentCubicReflection_base,
        originalFourierLaurentCubicOpenAlgebraEquiv_base,
        originalFourierLaurentCubicOpenAlgebraEquiv_base]
      have h : laurentCoordinateScale (-1 : Kˣ) (LaurentPolynomial.T 1) =
          -(LaurentPolynomial.T 1 : LaurentPolynomial K) := by
        simp only [laurentCoordinateScale, LaurentPolynomial.eval₂_T, zpow_one,
          Units.val_mul]
        change LaurentPolynomial.C (-1 : K) * LaurentPolynomial.T 1 = _
        rw [map_neg, map_one, neg_one_mul]
      rw [h, map_neg, LaurentPolynomial.invert_T, map_neg]
      exact (originalProperOverlapReflection_TnegOne n s hs).symm
  · change originalFourierLaurentCubicOpenAlgebraEquiv n s
        (originalFourierLaurentCubicReflection n s
          (primeASGenerator 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)))) =
      overlapReflection n s hs
        (originalFourierLaurentCubicOpenAlgebraEquiv n s
          (primeASGenerator 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s))))
    rw [originalFourierLaurentCubicReflection_generator,
      originalFourierLaurentCubicOpenAlgebraEquiv_generator]
    exact (originalProperOverlapReflection_cubicRoot n s hs).symm

theorem originalFourierLaurentCubicOpenIso_reflection (n : ℕ) (s : K) (hs : s ≠ 0) :
    Spec.map (CommRingCat.ofHom (overlapReflection n s hs).toRingHom) ≫
        (originalFourierLaurentCubicOpenIso n s).inv =
      (originalFourierLaurentCubicOpenIso n s).inv ≫
        Spec.map (CommRingCat.ofHom (originalFourierLaurentCubicReflection n s)) := by
  change Spec.map (CommRingCat.ofHom (overlapReflection n s hs).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (originalFourierLaurentCubicOpenAlgebraEquiv n s).toRingHom) =
    Spec.map (CommRingCat.ofHom (originalFourierLaurentCubicOpenAlgebraEquiv n s).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (originalFourierLaurentCubicReflection n s))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (originalFourierLaurentCubicOpenAlgebraEquiv_reflection n s hs).symm

end Ree.InfinityChart
