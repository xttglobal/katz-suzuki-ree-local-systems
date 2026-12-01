/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierProductCurve
public import Ladic.PrimeASTranslation
public import Mathlib.RingTheory.TensorProduct.Maps

/-! The original local Fourier product cover and original quadratic curve
carry the same cubic translation action under the constructed cover
comparison. Every cubic group element is retained. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory AlgebraicGeometry
open scoped TensorProduct
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem originalLocalFourierCubicQuotientAction (n : ℕ) (s : K)
    (c : Multiplicative (ZMod 3)) :
    (quadraticCurveQuotientHom n s).comp
        ((primeASDeckAction 3 (descentPhase n s) c).restrictScalars K).toAlgHom =
      (quadraticLocalCurveCubicAction n s c).toAlgHom.comp
        (quadraticCurveQuotientHom n s) := by
  apply localQuotientCurve_hom_ext n s
  · change quadraticCurveQuotientHom n s
      (primeASDeckAction 3 (descentPhase n s) c (algebraMap K[X] _ X)) =
        quadraticLocalCurveCubicAction n s c
          (quadraticCurveQuotientHom n s (localQuotientCurveX n s))
    rw [AlgEquiv.commutes, quadraticCurveQuotientHom_X, map_mul,
      AlgEquiv.commutes, map_pow, quadraticLocalCurveCubicAction_X]
    exact quadraticCurveQuotientHom_X n s
  · have hc : primeASConstant 3 (A := K[X]) c.toAdd =
        C (primeASConstant 3 (A := K) c.toAdd) := by
      rw [← ZMod.natCast_zmod_val c.toAdd]
      simp only [map_natCast]
    change quadraticCurveQuotientHom n s
        (primeASDeckEquiv 3 (descentPhase n s) c.toAdd
          (primeASGenerator 3 (descentPhase n s))) =
      quadraticLocalCurveCubicAction n s c
        (quadraticCurveQuotientHom n s (localQuotientCurveY n s))
    rw [primeASDeckEquiv_generator, hc, map_add]
    change quadraticCurveQuotientHom n s (localQuotientCurveY n s) +
        quadraticCurveQuotientHom n s
          (algebraMap K (LocalQuotientCurveAlgebra n s) (primeASConstant 3 c.toAdd)) = _
    rw [quadraticCurveQuotientHom_Y, AlgHom.commutes, quadraticLocalCurveCubicAction_Y]

def originalLocalFourierCubicTensorDeck (n : ℕ) (s : K)
    (c : Multiplicative (ZMod 3)) :
    OriginalLocalFourierProductAlgebra n s →ₐ[K[X]] OriginalLocalFourierProductAlgebra n s :=
  Algebra.TensorProduct.map (primeASDeckAction 3 (descentPhase n s) c).toAlgHom
    (AlgHom.id K[X] (OriginalLocalFourierQuadraticAlgebra s))

theorem originalLocalFourierProductCurveEquiv_cubic (n : ℕ) (s : K) (hs : s ≠ 0)
    (c : Multiplicative (ZMod 3)) :
    letI := quadraticCurveQuotientAlgebra n s
    (originalLocalFourierProductCurveEquiv n s hs).toRingHom.comp
        (originalLocalFourierCubicTensorDeck n s c).toRingHom =
      (quadraticLocalCurveCubicAction n s c).toRingHom.comp
        (originalLocalFourierProductCurveEquiv n s hs).toRingHom := by
  letI := quadraticCurveQuotientAlgebra n s
  let E := originalLocalFourierProductCurveEquiv n s hs
  have hq := originalLocalFourierCubicQuotientAction n s c
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro b
    change E (Algebra.TensorProduct.map
        (primeASDeckAction 3 (descentPhase n s) c).toAlgHom
        (AlgHom.id K[X] (OriginalLocalFourierQuadraticAlgebra s)) (b ⊗ₜ[K[X]] 1)) =
      quadraticLocalCurveCubicAction n s c (E (b ⊗ₜ[K[X]] 1))
    rw [Algebra.TensorProduct.map_tmul]
    simp only [AlgHom.id_apply]
    change E (algebraMap (LocalQuotientCurveAlgebra n s) _
        (primeASDeckAction 3 (descentPhase n s) c b)) =
      quadraticLocalCurveCubicAction n s c
        (E (algebraMap (LocalQuotientCurveAlgebra n s) _ b))
    rw [E.commutes, E.commutes]
    exact AlgHom.congr_fun hq b
  · apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro r
      change E (Algebra.TensorProduct.map
          (primeASDeckAction 3 (descentPhase n s) c).toAlgHom
          (AlgHom.id K[X] (OriginalLocalFourierQuadraticAlgebra s))
            (1 ⊗ₜ[K[X]] algebraMap K[X] (OriginalLocalFourierQuadraticAlgebra s) r)) =
        quadraticLocalCurveCubicAction n s c
          (E (1 ⊗ₜ[K[X]] algebraMap K[X] (OriginalLocalFourierQuadraticAlgebra s) r))
      rw [Algebra.TensorProduct.map_tmul]
      simp only [map_one, AlgHom.id_apply]
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
      change E (algebraMap (LocalQuotientCurveAlgebra n s) _
          (algebraMap K[X] (LocalQuotientCurveAlgebra n s) r)) =
        quadraticLocalCurveCubicAction n s c
          (E (algebraMap (LocalQuotientCurveAlgebra n s) _
            (algebraMap K[X] (LocalQuotientCurveAlgebra n s) r)))
      rw [E.commutes]
      have h := AlgHom.congr_fun hq (algebraMap K[X] (LocalQuotientCurveAlgebra n s) r)
      change quadraticCurveQuotientHom n s
          (primeASDeckAction 3 (descentPhase n s) c
            (algebraMap K[X] (LocalQuotientCurveAlgebra n s) r)) =
        quadraticLocalCurveCubicAction n s c
          (quadraticCurveQuotientHom n s
            (algebraMap K[X] (LocalQuotientCurveAlgebra n s) r)) at h
      rw [AlgEquiv.commutes] at h
      exact h
    · change E (Algebra.TensorProduct.map
          (primeASDeckAction 3 (descentPhase n s) c).toAlgHom
          (AlgHom.id K[X] (OriginalLocalFourierQuadraticAlgebra s))
            (1 ⊗ₜ[K[X]] quadraticKummerGenerator (C s * X))) =
        quadraticLocalCurveCubicAction n s c
          (E (1 ⊗ₜ[K[X]] quadraticKummerGenerator (C s * X)))
      rw [Algebra.TensorProduct.map_tmul]
      simp only [map_one, AlgHom.id_apply]
      change originalLocalFourierProductCurveEquiv n s hs
          (Algebra.TensorProduct.includeRight (quadraticKummerGenerator (C s * X))) =
        quadraticLocalCurveCubicAction n s c
          (originalLocalFourierProductCurveEquiv n s hs
            (Algebra.TensorProduct.includeRight (quadraticKummerGenerator (C s * X))))
      rw [originalLocalFourierProductCurveEquiv_root, quadraticLocalCurveCubicAction_X]

end Ree
