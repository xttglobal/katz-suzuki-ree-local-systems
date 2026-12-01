/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticASFunctionField
import Suzuki.AwayEmbedding

/-! Principal localizations of the affine and infinity charts, embedded
in their common quadratic function field.
-/

namespace Suzuki

variable {K : Type*} [Field K]

attribute [local instance] quadraticASGenericField

abbrev QuadraticAffineOverlap (K : Type*) [Field K] (n : ℕ) :=
  Localization.Away (quadraticASU (K := K) n)

abbrev QuadraticInfinityOverlap (K : Type*) [Field K] (n : ℕ) :=
  Localization.Away (quadraticInfinityZ (K := K) n)

theorem quadraticASAffineGenericMap_U_isUnit (n : ℕ) :
    IsUnit (quadraticASAffineGenericMap (K := K) n (quadraticASU (K := K) n)) := by
  rw [quadraticASAffineGenericMap_U]
  exact isUnit_iff_ne_zero.mpr (quadraticASGenericU_ne_zero n)

theorem quadraticInfinityGenericMap_Z_isUnit (n : ℕ) :
    IsUnit (quadraticInfinityGenericMap (K := K) n (quadraticInfinityZ (K := K) n)) := by
  rw [quadraticInfinityGenericMap_Z]
  exact isUnit_iff_ne_zero.mpr (inv_ne_zero (quadraticASGenericU_ne_zero n))

noncomputable def quadraticAffineOverlapEmbedding (n : ℕ) :
    QuadraticAffineOverlap K n →ₐ[K] QuadraticASGeneric K n :=
  IsLocalization.Away.liftAlgHom (quadraticASU (K := K) n) (quadraticASAffineGenericMap_U_isUnit n)

noncomputable def quadraticInfinityOverlapEmbedding (n : ℕ) :
    QuadraticInfinityOverlap K n →ₐ[K] QuadraticASGeneric K n :=
  IsLocalization.Away.liftAlgHom (quadraticInfinityZ (K := K) n) (quadraticInfinityGenericMap_Z_isUnit n)

theorem quadraticAffineOverlapEmbedding_base (n : ℕ)
    (x : ASAlgebra (quadraticASPolynomial (K := K) n)) :
    quadraticAffineOverlapEmbedding n (algebraMap _ (QuadraticAffineOverlap K n) x) =
      quadraticASAffineGenericMap n x :=
  IsLocalization.Away.lift_eq (quadraticASU (K := K) n) (quadraticASAffineGenericMap_U_isUnit n) x

theorem quadraticInfinityOverlapEmbedding_base (n : ℕ) (x : QuadraticInfinityAlgebra K n) :
    quadraticInfinityOverlapEmbedding n (algebraMap _ (QuadraticInfinityOverlap K n) x) =
      quadraticInfinityGenericMap n x :=
  IsLocalization.Away.lift_eq (quadraticInfinityZ (K := K) n) (quadraticInfinityGenericMap_Z_isUnit n) x

theorem quadraticAffineOverlapEmbedding_injective (n : ℕ) :
    Function.Injective (quadraticAffineOverlapEmbedding (K := K) n) :=
  awayLiftAlgHom_injective _ _ _ (quadraticASAffineGenericMap_injective n)

theorem quadraticInfinityOverlapEmbedding_injective (n : ℕ) :
    Function.Injective (quadraticInfinityOverlapEmbedding (K := K) n) :=
  awayLiftAlgHom_injective _ _ _ (quadraticInfinityGenericMap_injective n)

noncomputable def quadraticAffineOverlapU (n : ℕ) : QuadraticAffineOverlap K n :=
  algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n)) (QuadraticAffineOverlap K n) (quadraticASU (K := K) n)

noncomputable def quadraticAffineOverlapV (n : ℕ) : QuadraticAffineOverlap K n :=
  algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n)) (QuadraticAffineOverlap K n) (quadraticASV (K := K) n)

noncomputable def quadraticAffineOverlapUInv (n : ℕ) : QuadraticAffineOverlap K n :=
  IsLocalization.Away.invSelf (quadraticASU (K := K) n)

noncomputable def quadraticInfinityOverlapZ (n : ℕ) : QuadraticInfinityOverlap K n :=
  algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityOverlap K n) (quadraticInfinityZ (K := K) n)

noncomputable def quadraticInfinityOverlapW (n : ℕ) : QuadraticInfinityOverlap K n :=
  algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityOverlap K n) (quadraticInfinityW (K := K) n)

noncomputable def quadraticInfinityOverlapZInv (n : ℕ) : QuadraticInfinityOverlap K n :=
  IsLocalization.Away.invSelf (quadraticInfinityZ (K := K) n)

theorem quadraticAffineOverlapEmbedding_U (n : ℕ) :
    quadraticAffineOverlapEmbedding (K := K) n (quadraticAffineOverlapU n) = quadraticASGenericU n :=
  (quadraticAffineOverlapEmbedding_base n _).trans (quadraticASAffineGenericMap_U n)

theorem quadraticAffineOverlapEmbedding_V (n : ℕ) :
    quadraticAffineOverlapEmbedding (K := K) n (quadraticAffineOverlapV n) = quadraticASGenericV n :=
  (quadraticAffineOverlapEmbedding_base n _).trans (quadraticASAffineGenericMap_V n)

theorem quadraticInfinityOverlapEmbedding_Z (n : ℕ) :
    quadraticInfinityOverlapEmbedding (K := K) n (quadraticInfinityOverlapZ n) = quadraticASInfinityZ n :=
  (quadraticInfinityOverlapEmbedding_base n _).trans (quadraticInfinityGenericMap_Z n)

theorem quadraticInfinityOverlapEmbedding_W (n : ℕ) :
    quadraticInfinityOverlapEmbedding (K := K) n (quadraticInfinityOverlapW n) = quadraticASInfinityW n :=
  (quadraticInfinityOverlapEmbedding_base n _).trans (quadraticInfinityGenericMap_W n)

theorem quadraticAffineOverlapEmbedding_UInv (n : ℕ) :
    quadraticAffineOverlapEmbedding (K := K) n (quadraticAffineOverlapUInv n) = quadraticASInfinityZ n := by
  have hh := map_away_invSelf_to_field (S := QuadraticAffineOverlap K n)
    (quadraticASU (K := K) n) (quadraticAffineOverlapEmbedding n).toRingHom
    (by
      change quadraticAffineOverlapEmbedding n (quadraticAffineOverlapU n) ≠ 0
      rw [quadraticAffineOverlapEmbedding_U]
      exact quadraticASGenericU_ne_zero n)
  change quadraticAffineOverlapEmbedding n (quadraticAffineOverlapUInv n) =
    (quadraticAffineOverlapEmbedding n (quadraticAffineOverlapU n))⁻¹ at hh
  rw [quadraticAffineOverlapEmbedding_U] at hh
  exact hh

theorem quadraticInfinityOverlapEmbedding_ZInv (n : ℕ) :
    quadraticInfinityOverlapEmbedding (K := K) n (quadraticInfinityOverlapZInv n) = quadraticASGenericU n := by
  have hh := map_away_invSelf_to_field (S := QuadraticInfinityOverlap K n)
    (quadraticInfinityZ (K := K) n) (quadraticInfinityOverlapEmbedding n).toRingHom
    (by
      change quadraticInfinityOverlapEmbedding n (quadraticInfinityOverlapZ n) ≠ 0
      rw [quadraticInfinityOverlapEmbedding_Z]
      exact inv_ne_zero (quadraticASGenericU_ne_zero n))
  change quadraticInfinityOverlapEmbedding n (quadraticInfinityOverlapZInv n) =
    (quadraticInfinityOverlapEmbedding n (quadraticInfinityOverlapZ n))⁻¹ at hh
  rw [quadraticInfinityOverlapEmbedding_Z, quadraticASInfinityZ, inv_inv] at hh
  exact hh

theorem quadraticInfinityOverlapEmbedding_recoveredV (n : ℕ) :
    quadraticInfinityOverlapEmbedding (K := K) n
      (quadraticInfinityOverlapW n * quadraticInfinityOverlapZInv n ^ (h n + 1)) = quadraticASGenericV n := by
  rw [map_mul, map_pow, quadraticInfinityOverlapEmbedding_W, quadraticInfinityOverlapEmbedding_ZInv,
    quadraticASInfinityW, quadraticASInfinityZ, mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (quadraticASGenericU_ne_zero n), one_pow, mul_one]

end Suzuki
