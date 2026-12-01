/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.UnitGaussCoupledSignAction
import Ladic.IntegralNormGaussianASModel

/-! Polynomial chart identities proved before specialization: the
integral Gaussian phase retains the original embedded phase, and the
coupled completed action preserves the entire strict chart error. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false

theorem normIntegralGaussianPhase_embedding_original {K R : Type} [Field K] [NormedCommRing R]
    (hna : IsNonarchimedean (norm : R → ℝ)) (h1 : ‖(1 : R)‖ = 1)
    (embedding : K[X] →+* R) (P : K[X]) (hZ : ‖embedding X‖ ≤ 1)
    (hError : ‖embedding (P - X ^ 2)‖ < 1) :
    (normIntegralGaussianPhase hna h1 (embedding X) (embedding (P - X ^ 2)) hZ hError : R) =
      embedding P := by
  change embedding X ^ 2 + embedding (P - X ^ 2) = embedding P
  rw [embedding.map_sub, embedding.map_pow]
  ring

theorem unitGaussCoupledCompletion_error_fixed {K : Type} [Field K]
    (v : Valuation K NNReal) (sigma : K ≃+* K) (hsigma : ∀ x : K, v (sigma x) = v x)
    (P : K[X]) (hP : (P.map sigma.toRingHom).comp (-X) = P) :
    unitGaussCoupledCompletionEquiv v sigma hsigma (polynomialUnitGaussEmbedding v (P - X ^ 2)) =
      polynomialUnitGaussEmbedding v (P - X ^ 2) := by
  rw [unitGaussCoupledCompletion_embedding]
  apply congrArg (polynomialUnitGaussEmbedding v)
  rw [unitGaussCoupledPolynomial_apply, Polynomial.map_sub, Polynomial.sub_comp, hP]
  have hsq : (-X : K[X]) ^ 2 = X ^ 2 := by ring
  rw [Polynomial.map_pow, Polynomial.map_X, Polynomial.pow_comp, Polynomial.X_comp, hsq]

end Ladic
