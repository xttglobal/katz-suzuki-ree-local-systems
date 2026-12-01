/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticOverlapRings

/-! Each chart maps into the principal overlap of the other chart. The
coordinate changes agree with the embeddings in the common generic field.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K]

attribute [local instance] quadraticASGenericField

theorem quadraticAffineOverlap_infinity_equation (n : ℕ) :
    (quadraticAffineOverlapV (K := K) n * quadraticAffineOverlapUInv n ^ (h n + 1)) ^ 2 +
      (quadraticAffineOverlapV n * quadraticAffineOverlapUInv n ^ (h n + 1)) *
        quadraticAffineOverlapUInv n ^ (h n + 1) =
      quadraticAffineOverlapUInv n + quadraticAffineOverlapUInv n ^ (h n + 1) := by
  apply quadraticAffineOverlapEmbedding_injective n
  simp only [map_add, map_mul, map_pow, quadraticAffineOverlapEmbedding_V, quadraticAffineOverlapEmbedding_UInv]
  exact quadraticASInfinity_equation n

noncomputable def quadraticInfinityToAffineOverlap (n : ℕ) :
    QuadraticInfinityAlgebra K n →ₐ[K] QuadraticAffineOverlap K n :=
  AdjoinRoot.liftAlgHom (quadraticInfinityPolynomial n) (aeval (quadraticAffineOverlapUInv n))
    (quadraticAffineOverlapV n * quadraticAffineOverlapUInv n ^ (h n + 1)) (by
      change eval₂ (aeval (quadraticAffineOverlapUInv n)).toRingHom
        (quadraticAffineOverlapV n * quadraticAffineOverlapUInv n ^ (h n + 1))
        (X ^ 2 + C (X ^ (h n + 1)) * X - C (X + X ^ (h n + 1))) = 0
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
      change _ + aeval (quadraticAffineOverlapUInv n) (X ^ (h n + 1)) * _ -
        aeval (quadraticAffineOverlapUInv n) (X + X ^ (h n + 1)) = 0
      simp only [map_add, map_pow, aeval_X]
      exact sub_eq_zero.mpr (by simpa only [mul_comm] using quadraticAffineOverlap_infinity_equation (K := K) n))

theorem quadraticInfinityToAffineOverlap_Z (n : ℕ) :
    quadraticInfinityToAffineOverlap (K := K) n (quadraticInfinityZ n) = quadraticAffineOverlapUInv n := by
  rw [quadraticInfinityToAffineOverlap, quadraticInfinityZ, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.liftAlgHom_of, aeval_X]

theorem quadraticInfinityToAffineOverlap_W (n : ℕ) :
    quadraticInfinityToAffineOverlap (K := K) n (quadraticInfinityW n) =
      quadraticAffineOverlapV n * quadraticAffineOverlapUInv n ^ (h n + 1) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem quadraticInfinityToAffineOverlap_generic (n : ℕ) :
    (quadraticAffineOverlapEmbedding (K := K) n).comp (quadraticInfinityToAffineOverlap n) =
      quadraticInfinityGenericMap n := by
  apply quadraticInfinity_algHom_ext
  · rw [AlgHom.comp_apply, quadraticInfinityToAffineOverlap_Z, quadraticAffineOverlapEmbedding_UInv,
      quadraticInfinityGenericMap_Z]
  · rw [AlgHom.comp_apply, quadraticInfinityToAffineOverlap_W, map_mul, map_pow,
      quadraticAffineOverlapEmbedding_V, quadraticAffineOverlapEmbedding_UInv, quadraticInfinityGenericMap_W]
    rfl

theorem quadraticInfinityOverlap_affine_equation (n : ℕ) :
    (quadraticInfinityOverlapW (K := K) n * quadraticInfinityOverlapZInv n ^ (h n + 1)) ^ 2 +
      quadraticInfinityOverlapW n * quadraticInfinityOverlapZInv n ^ (h n + 1) =
      quadraticInfinityOverlapZInv n ^ (h n + 1) + quadraticInfinityOverlapZInv n ^ (2 * h n + 1) := by
  apply quadraticInfinityOverlapEmbedding_injective n
  simp only [map_add, map_pow, quadraticInfinityOverlapEmbedding_recoveredV,
    quadraticInfinityOverlapEmbedding_ZInv]
  exact quadraticASGeneric_equation n

noncomputable def quadraticAffineToInfinityOverlap (n : ℕ) :
    ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] QuadraticInfinityOverlap K n :=
  AdjoinRoot.liftAlgHom (asPolynomial (quadraticASPolynomial n)) (aeval (quadraticInfinityOverlapZInv n))
    (quadraticInfinityOverlapW n * quadraticInfinityOverlapZInv n ^ (h n + 1)) (by
      rw [asPolynomial_eval₂]
      change _ + _ - aeval (quadraticInfinityOverlapZInv n) (X ^ (h n + 1) + X ^ (2 * h n + 1)) = 0
      rw [map_add, map_pow, map_pow, aeval_X]
      exact sub_eq_zero.mpr (quadraticInfinityOverlap_affine_equation n))

theorem quadraticAffineToInfinityOverlap_U (n : ℕ) :
    quadraticAffineToInfinityOverlap (K := K) n (quadraticASU n) = quadraticInfinityOverlapZInv n := by
  rw [quadraticAffineToInfinityOverlap, quadraticASU, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.liftAlgHom_of, aeval_X]

theorem quadraticAffineToInfinityOverlap_V (n : ℕ) :
    quadraticAffineToInfinityOverlap (K := K) n (quadraticASV n) =
      quadraticInfinityOverlapW n * quadraticInfinityOverlapZInv n ^ (h n + 1) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem quadraticAffineToInfinityOverlap_generic (n : ℕ) :
    (quadraticInfinityOverlapEmbedding (K := K) n).comp (quadraticAffineToInfinityOverlap n) =
      quadraticASAffineGenericMap n := by
  apply quadraticAS_algHom_ext
  · rw [AlgHom.comp_apply, quadraticAffineToInfinityOverlap_U, quadraticInfinityOverlapEmbedding_ZInv,
      quadraticASAffineGenericMap_U]
  · rw [AlgHom.comp_apply, quadraticAffineToInfinityOverlap_V, quadraticInfinityOverlapEmbedding_recoveredV,
      quadraticASAffineGenericMap_V]

end Suzuki
