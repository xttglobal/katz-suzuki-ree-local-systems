/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentClusterScalarCoefficients
import Ladic.NativeASPhaseFrobeniusReduction
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.LinearCombination

/- Roots for the source's reduced scalar, using the unchanged original
V_A and its derived finite coefficients. -/
noncomputable section
namespace Ree.LaurentTower
open CoordinateChange Ladic
set_option autoImplicit false
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def originalClusterThirdASPrimitive (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : Extension n :=
  nativeFrobeniusTraceScalar (2 * n + 1)
    (originalClusterLambda n eta * originalLaurentTranslatedV n a)

theorem originalClusterThirdASPrimitive_equation (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterThirdASPrimitive n eta a ^ 3 - originalClusterThirdASPrimitive n eta a =
      originalClusterLambda n eta *
        ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n := by
  rw [originalClusterThirdASPrimitive, nativeFrobeniusTraceScalar_equation]
  change (originalClusterLambda n eta * originalLaurentTranslatedV n a) ^ q n -
    originalClusterLambda n eta * originalLaurentTranslatedV n a = _
  rw [mul_pow, originalClusterLambda_pow_q, ← mul_sub, originalLaurentTranslatedV_equation]
  exact (mul_assoc _ _ _).symm

def originalClusterReducedScalarASPrimitive (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : Extension n :=
  originalClusterThirdASPrimitive n eta a -
    nativeFrobeniusTraceScalar n
      (originalClusterMu n eta * ((coordinates n).R + constantEmbedding n a) ^ (3 * h n + 2))

theorem originalClusterReducedScalarASPrimitive_equation (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterReducedScalarASPrimitive n eta a ^ 3 -
      originalClusterReducedScalarASPrimitive n eta a =
    originalClusterZeta n eta * originalClusterR n a ^ (3 * h n + 2) +
      originalClusterZeta n eta ^ h n * originalClusterR n a ^ (2 * h n + 1) := by
  have hr : ((coordinates n).R + constantEmbedding n a) ^ q n -
      ((coordinates n).R + constantEmbedding n a) = pole n := by
    change lang n ((coordinates n).R + constantEmbedding n a) = pole n
    rw [lang_add, (equations n).1]
    simp only [lang, constant_pow_q, sub_self, add_zero]
  have hred := nativeASPhaseFrobeniusReduction n (q n)
    (originalClusterLambda n eta) (originalClusterMu n eta)
    ((coordinates n).R + constantEmbedding n a) (q_eq n) (originalClusterMu_pow_h n eta)
  change originalClusterLambda n eta *
      ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) *
        (((coordinates n).R + constantEmbedding n a) ^ q n -
          ((coordinates n).R + constantEmbedding n a)) -
      (originalClusterMu n eta *
          ((coordinates n).R + constantEmbedding n a) ^ (3 * h n + 2) -
        originalClusterLambda n eta *
          ((coordinates n).R + constantEmbedding n a) ^ (2 * h n + 1)) =
    nativeFrobeniusTraceScalar n
      (originalClusterMu n eta * ((coordinates n).R + constantEmbedding n a) ^ (3 * h n + 2)) ^ 3 -
    nativeFrobeniusTraceScalar n
      (originalClusterMu n eta * ((coordinates n).R + constantEmbedding n a) ^ (3 * h n + 2)) at hred
  rw [hr] at hred
  have hz := originalClusterThirdASPrimitive_equation n eta a
  have hc := originalCluster_reducedScalar_coordinate n eta a
  rw [originalClusterReducedScalarASPrimitive, sub_pow_char]
  linear_combination hz + hred - hc

end Ree.LaurentTower
