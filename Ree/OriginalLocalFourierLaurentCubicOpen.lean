/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierCommonOpen
public import Ree.ReeCurveProper
public import Ladic.PrimeASCoverCore
public import Ladic.PrimeASTranslation
public import Mathlib.Algebra.Polynomial.Laurent

/-! The displayed original quadratic phase on the Laurent x-line is the
proper curve's common open. The reciprocal coordinate of the proper
infinity chart is inverted explicitly; neither the original coefficient
phase nor the original proper curve is replaced. -/

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance originalFourierCubicOpenLaurentCharP : CharP (LaurentPolynomial K) 3 :=
  charP_of_injective_ringHom (LaurentPolynomial.C : K →+* LaurentPolynomial K).injective 3

theorem originalFourierLaurentInvert_toLaurent :
    (LaurentPolynomial.invert (R := K)).toRingHom.comp Polynomial.toLaurent =
      oppositeCoordinate (K := K) := by
  apply Polynomial.ringHom_ext
  · intro a
    change LaurentPolynomial.invert (Polynomial.toLaurent (C a)) = oppositeCoordinate (C a)
    rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
    exact (Polynomial.eval₂_C _ _).symm
  · change LaurentPolynomial.invert (Polynomial.toLaurent (X : K[X])) = oppositeCoordinate X
    rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
    exact (Polynomial.eval₂_X _ _).symm

theorem originalFourierLaurentInvert_quadraticPhase (n : ℕ) (s : K) :
    LaurentPolynomial.invert (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) =
      oppositePhase n s :=
  RingHom.congr_fun originalFourierLaurentInvert_toLaurent (quadraticLocalCubicPhase n s)

def originalFourierLaurentCubicOpenAlgebraEquiv (n : ℕ) (s : K) :
    PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) ≃ₐ[K]
      OverlapAlgebra n s :=
  AdjoinRoot.mapAlgEquiv (LaurentPolynomial.invert (R := K))
    (primeASPolynomial 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)))
    (primeASPolynomial 3 (oppositePhase n s)) (by
      have hp : (primeASPolynomial 3
          (Polynomial.toLaurent (quadraticLocalCubicPhase n s))).map
            (LaurentPolynomial.invert (R := K)).toRingHom =
          primeASPolynomial 3 (oppositePhase n s) := by
        simp only [primeASPolynomial, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C]
        change X ^ 3 - X - C (LaurentPolynomial.invert
          (Polynomial.toLaurent (quadraticLocalCubicPhase n s))) =
          X ^ 3 - X - C (oppositePhase n s)
        rw [originalFourierLaurentInvert_quadraticPhase]
      change Associated ((primeASPolynomial 3
        (Polynomial.toLaurent (quadraticLocalCubicPhase n s))).map
          (LaurentPolynomial.invert (R := K)).toRingHom)
        (primeASPolynomial 3 (oppositePhase n s))
      rw [hp])

theorem originalFourierLaurentCubicOpenAlgebraEquiv_base (n : ℕ) (s : K)
    (p : LaurentPolynomial K) :
    originalFourierLaurentCubicOpenAlgebraEquiv n s
      (algebraMap (LaurentPolynomial K)
        (PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s))) p) =
      algebraMap (LaurentPolynomial K) (OverlapAlgebra n s) (LaurentPolynomial.invert p) := by
  change AdjoinRoot.mapAlgEquiv _ _ _ _ (AdjoinRoot.of _ p) = AdjoinRoot.of _ _
  simp only [AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_of]
  rfl

theorem originalFourierLaurentCubicOpenAlgebraEquiv_generator (n : ℕ) (s : K) :
    originalFourierLaurentCubicOpenAlgebraEquiv n s
      (primeASGenerator 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s))) =
      primeASGenerator 3 (oppositePhase n s) := by
  change AdjoinRoot.mapAlgEquiv _ _ _ _ (AdjoinRoot.root _) = AdjoinRoot.root _
  simp only [AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

def originalFourierLaurentCubicOpenIso (n : ℕ) (s : K) :
    primeASCover 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) ≅ overlap n s :=
  Scheme.Spec.mapIso
    (originalFourierLaurentCubicOpenAlgebraEquiv n s).symm.toRingEquiv.toCommRingCatIso.op

theorem originalFourierLaurentCubicOpenIso_projection (n : ℕ) (s : K) :
    (originalFourierLaurentCubicOpenIso n s).inv ≫
      primeASCoverMap 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) =
    overlapProjection n s ≫
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := K)).toRingHom) := by
  change Spec.map (CommRingCat.ofHom
      (originalFourierLaurentCubicOpenAlgebraEquiv n s).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial K)
        (PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s))))) =
    Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial K) (OverlapAlgebra n s))) ≫
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := K)).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact originalFourierLaurentCubicOpenAlgebraEquiv_base n s p

theorem originalFourierLaurentCubicOpenAlgebraEquiv_cubic
    (n : ℕ) (s : K) (c : Multiplicative (ZMod 3)) :
    (originalFourierLaurentCubicOpenAlgebraEquiv n s).toRingHom.comp
        (primeASDeckAction 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) c).toRingHom =
      (primeASDeckAction 3 (oppositePhase n s) c).toRingHom.comp
        (originalFourierLaurentCubicOpenAlgebraEquiv n s).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change originalFourierLaurentCubicOpenAlgebraEquiv n s
        (primeASDeckAction 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) c
          (algebraMap (LaurentPolynomial K) _ p)) =
      primeASDeckAction 3 (oppositePhase n s) c
        (originalFourierLaurentCubicOpenAlgebraEquiv n s
          (algebraMap (LaurentPolynomial K) _ p))
    rw [AlgEquiv.commutes, originalFourierLaurentCubicOpenAlgebraEquiv_base,
      AlgEquiv.commutes]
  · change originalFourierLaurentCubicOpenAlgebraEquiv n s
        (primeASDeckEquiv 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)) c.toAdd
          (primeASGenerator 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s)))) =
      primeASDeckEquiv 3 (oppositePhase n s) c.toAdd
        (originalFourierLaurentCubicOpenAlgebraEquiv n s
          (primeASGenerator 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n s))))
    rw [primeASDeckEquiv_generator, map_add,
      originalFourierLaurentCubicOpenAlgebraEquiv_generator, primeASDeckEquiv_generator]
    congr 1
    change originalFourierLaurentCubicOpenAlgebraEquiv n s
        (algebraMap (LaurentPolynomial K) _ (primeASConstant 3 c.toAdd)) =
      algebraMap (LaurentPolynomial K) _ (primeASConstant 3 c.toAdd)
    rw [originalFourierLaurentCubicOpenAlgebraEquiv_base,
      ← ZMod.natCast_zmod_val c.toAdd]
    simp only [map_natCast]

end Ree.InfinityChart
