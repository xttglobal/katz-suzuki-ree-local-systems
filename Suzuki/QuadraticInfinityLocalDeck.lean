/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinityLocalCoordinates

/-! The cyclic generator acts on the infinity local ring. The local map
is constructed by the universal properties of the chart and its
localization, and is intertwined with the generic-field action.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

attribute [local instance] quadraticASGenericField

theorem quadraticInfinityLocalShift_equation (n : ℕ) :
    quadraticInfinityLocalShiftW (K := K) n ^ 2 +
        quadraticInfinityLocalShiftW n * quadraticInfinityLocalShiftZ n ^ (h n + 1) =
      quadraticInfinityLocalShiftZ n + quadraticInfinityLocalShiftZ n ^ (h n + 1) := by
  apply quadraticInfinityLocalEmbedding_injective n
  simp only [map_add, map_mul, map_pow]
  rw [quadraticInfinityLocalEmbedding_shiftW n (1 : K) one_ne_zero,
    quadraticInfinityLocalEmbedding_shiftZ n (1 : K) one_ne_zero]
  simpa only [map_add, map_mul, map_pow] using
    congrArg (quadraticASGenericDeckGenerator n (1 : K) one_ne_zero) (quadraticASInfinity_equation n)

noncomputable def quadraticInfinityShiftChartMap (n : ℕ) :
    QuadraticInfinityAlgebra K n →ₐ[K] QuadraticInfinityLocalRing K n :=
  AdjoinRoot.liftAlgHom (quadraticInfinityPolynomial n)
    (aeval (quadraticInfinityLocalShiftZ n)) (quadraticInfinityLocalShiftW n) (by
      change eval₂ (aeval (quadraticInfinityLocalShiftZ n)).toRingHom (quadraticInfinityLocalShiftW n)
        (X ^ 2 + C (X ^ (h n + 1)) * X - C (X + X ^ (h n + 1))) = 0
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
      change quadraticInfinityLocalShiftW (K := K) n ^ 2 +
        aeval (quadraticInfinityLocalShiftZ n) (X ^ (h n + 1)) * quadraticInfinityLocalShiftW n -
        aeval (quadraticInfinityLocalShiftZ n) (X + X ^ (h n + 1)) = 0
      simp only [map_add, map_pow, aeval_X]
      exact sub_eq_zero.mpr (by simpa only [mul_comm] using quadraticInfinityLocalShift_equation n))

theorem quadraticInfinityShiftChartMap_Z (n : ℕ) :
    quadraticInfinityShiftChartMap (K := K) n (quadraticInfinityZ n) = quadraticInfinityLocalShiftZ n := by
  rw [quadraticInfinityShiftChartMap, quadraticInfinityZ, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.liftAlgHom_of, aeval_X]

theorem quadraticInfinityShiftChartMap_W (n : ℕ) :
    quadraticInfinityShiftChartMap (K := K) n (quadraticInfinityW n) = quadraticInfinityLocalShiftW n :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem quadraticInfinityShiftChartMap_reduction (n : ℕ) :
    (quadraticInfinityLocalReductionAlgHom (K := K) n).comp (quadraticInfinityShiftChartMap n) =
      quadraticInfinityOrigin n := by
  apply quadraticInfinity_algHom_ext
  · change quadraticInfinityLocalReduction n (quadraticInfinityShiftChartMap n (quadraticInfinityZ n)) = _
    rw [quadraticInfinityShiftChartMap_Z, quadraticInfinityLocalReduction_shiftZ, quadraticInfinityOrigin_Z]
  · change quadraticInfinityLocalReduction n (quadraticInfinityShiftChartMap n (quadraticInfinityW n)) = _
    rw [quadraticInfinityShiftChartMap_W, quadraticInfinityLocalReduction_shiftW, quadraticInfinityOrigin_W]

theorem quadraticInfinityShiftChartMap_units (n : ℕ) (x : (quadraticInfinityIdeal (K := K) n).primeCompl) :
    IsUnit (quadraticInfinityShiftChartMap (K := K) n (x : QuadraticInfinityAlgebra K n)) := by
  rw [quadraticInfinityLocal_isUnit_iff]
  have hh := congrArg (fun f : QuadraticInfinityAlgebra K n →ₐ[K] K => f x)
    (quadraticInfinityShiftChartMap_reduction n)
  change quadraticInfinityLocalReduction n (quadraticInfinityShiftChartMap n x) =
    quadraticInfinityOrigin (K := K) n (x : QuadraticInfinityAlgebra K n) at hh
  rw [hh]
  exact x.property

noncomputable def quadraticInfinityLocalDeckHom (n : ℕ) :
    QuadraticInfinityLocalRing K n →ₐ[K] QuadraticInfinityLocalRing K n :=
  IsLocalization.liftAlgHom (quadraticInfinityShiftChartMap_units n)

theorem quadraticInfinityLocalDeckHom_base (n : ℕ) (x : QuadraticInfinityAlgebra K n) :
    quadraticInfinityLocalDeckHom n (algebraMap _ (QuadraticInfinityLocalRing K n) x) =
      quadraticInfinityShiftChartMap n x :=
  IsLocalization.lift_eq (quadraticInfinityShiftChartMap_units n) x

theorem quadraticInfinityLocalDeckHom_Z (n : ℕ) :
    quadraticInfinityLocalDeckHom (K := K) n (quadraticInfinityLocalZ n) = quadraticInfinityLocalShiftZ n :=
  (quadraticInfinityLocalDeckHom_base n _).trans (quadraticInfinityShiftChartMap_Z (K := K) n)

theorem quadraticInfinityLocalDeckHom_W (n : ℕ) :
    quadraticInfinityLocalDeckHom (K := K) n (quadraticInfinityLocalW n) = quadraticInfinityLocalShiftW n :=
  (quadraticInfinityLocalDeckHom_base n _).trans (quadraticInfinityShiftChartMap_W (K := K) n)

theorem quadraticInfinityShiftChartMap_generic (n : ℕ) (a : K) (ha : a ≠ 0) :
    (quadraticInfinityLocalEmbedding n).comp (quadraticInfinityShiftChartMap n) =
      (quadraticASGenericDeckGenerator n a ha).toAlgHom.comp (quadraticInfinityGenericMap n) := by
  apply quadraticInfinity_algHom_ext
  · simp only [AlgHom.comp_apply, quadraticInfinityShiftChartMap_Z, quadraticInfinityGenericMap_Z,
      AlgEquiv.coe_toAlgHom]
    exact quadraticInfinityLocalEmbedding_shiftZ n a ha
  · simp only [AlgHom.comp_apply, quadraticInfinityShiftChartMap_W, quadraticInfinityGenericMap_W,
      AlgEquiv.coe_toAlgHom]
    exact quadraticInfinityLocalEmbedding_shiftW n a ha

theorem quadraticInfinityLocalDeckHom_generic (n : ℕ) (a : K) (ha : a ≠ 0)
    (x : QuadraticInfinityLocalRing K n) :
    quadraticInfinityLocalEmbedding n (quadraticInfinityLocalDeckHom n x) =
      quadraticASGenericDeckGenerator n a ha (quadraticInfinityLocalEmbedding n x) := by
  have hh : (quadraticInfinityLocalEmbedding n).comp (quadraticInfinityLocalDeckHom n) =
      (quadraticASGenericDeckGenerator n a ha).toAlgHom.comp (quadraticInfinityLocalEmbedding n) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (quadraticInfinityIdeal (K := K) n).primeCompl
    apply RingHom.ext
    intro y
    change quadraticInfinityLocalEmbedding n (quadraticInfinityLocalDeckHom n (algebraMap _ _ y)) = _
    rw [quadraticInfinityLocalDeckHom_base]
    change quadraticInfinityLocalEmbedding n (quadraticInfinityShiftChartMap n y) =
      quadraticASGenericDeckGenerator n a ha (quadraticInfinityLocalEmbedding n (algebraMap _ _ y))
    rw [quadraticInfinityLocalEmbedding_base]
    exact congrArg (fun f : QuadraticInfinityAlgebra K n →ₐ[K] QuadraticASGeneric K n => f y)
      (quadraticInfinityShiftChartMap_generic n a ha)
  exact congrArg (fun f : QuadraticInfinityLocalRing K n →ₐ[K] QuadraticASGeneric K n => f x) hh

end Suzuki
