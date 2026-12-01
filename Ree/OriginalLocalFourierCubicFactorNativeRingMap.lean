/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierQuadraticLaurentReflection
public import Ree.OriginalLocalFourierQuadraticLaurentCoefficient
public import Ree.OriginalLocalFourierLaurentCubicReflection

/-! The original cubic factor maps into the quadratic-phase cover by
W=x²/s and the unchanged universal cubic root. Its image is fixed by the
reflection, before Scheme pullbacks or coefficient casts. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalLocalFourierCubicFactorNativeRingMap (n : ℕ) (s : Kˣ) :
    PrimeASAlgebra 3 (Polynomial.toLaurent (descentPhase n (s : K))) →+*
      PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) :=
  AdjoinRoot.lift (f := primeASPolynomial 3 (Polynomial.toLaurent (descentPhase n (s : K))))
    ((algebraMap (LaurentPolynomial K) _).comp (originalLocalFourierQuadraticLaurentMap s))
    (primeASGenerator 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K)))) (by
      simp only [primeASPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.comp_apply]
      rw [primeASGenerator_equation, originalLocalFourierQuadraticLaurentPhase]
      exact sub_self _)

theorem originalLocalFourierCubicFactorNativeRingMap_base (n : ℕ) (s : Kˣ)
    (p : LaurentPolynomial K) :
    originalLocalFourierCubicFactorNativeRingMap n s
        (algebraMap (LaurentPolynomial K) _ p) =
      algebraMap (LaurentPolynomial K) _ (originalLocalFourierQuadraticLaurentMap s p) := by
  exact AdjoinRoot.lift_of _

theorem originalLocalFourierCubicFactorNativeRingMap_root (n : ℕ) (s : Kˣ) :
    originalLocalFourierCubicFactorNativeRingMap n s
        (primeASGenerator 3 (Polynomial.toLaurent (descentPhase n (s : K)))) =
      primeASGenerator 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) := by
  exact AdjoinRoot.lift_root _

theorem originalLocalFourierCubicFactorNativeRingMap_reflection (n : ℕ) (s : Kˣ) :
    (InfinityChart.originalFourierLaurentCubicReflection n (s : K)).comp
        (originalLocalFourierCubicFactorNativeRingMap n s) =
      originalLocalFourierCubicFactorNativeRingMap n s := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change InfinityChart.originalFourierLaurentCubicReflection n (s : K)
        (originalLocalFourierCubicFactorNativeRingMap n s
          (algebraMap (LaurentPolynomial K) _ p)) =
      originalLocalFourierCubicFactorNativeRingMap n s (algebraMap (LaurentPolynomial K) _ p)
    rw [originalLocalFourierCubicFactorNativeRingMap_base,
      InfinityChart.originalFourierLaurentCubicReflection_base]
    exact congrArg (algebraMap (LaurentPolynomial K) _)
      (RingHom.congr_fun (originalLocalFourierQuadraticLaurentMap_sign s) p)
  · change InfinityChart.originalFourierLaurentCubicReflection n (s : K)
        (originalLocalFourierCubicFactorNativeRingMap n s (primeASGenerator 3 _)) =
      originalLocalFourierCubicFactorNativeRingMap n s (primeASGenerator 3 _)
    rw [originalLocalFourierCubicFactorNativeRingMap_root,
      InfinityChart.originalFourierLaurentCubicReflection_generator]

end Ree
