/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinityLocalDeck

/-! The local cyclic endomorphism is an automorphism of order four. Its
action agrees with the original deck generator in the generic field and
fixes the residue field.
-/

namespace Suzuki

variable {K : Type*} [Field K] [CharP K 2]

attribute [local instance] quadraticASGenericField

theorem quadraticInfinityLocalDeckHom_fourfold (n : ℕ) (x : QuadraticInfinityLocalRing K n) :
    quadraticInfinityLocalDeckHom n (quadraticInfinityLocalDeckHom n
      (quadraticInfinityLocalDeckHom n (quadraticInfinityLocalDeckHom n x))) = x := by
  apply quadraticInfinityLocalEmbedding_injective n
  rw [quadraticInfinityLocalDeckHom_generic n (1 : K) one_ne_zero,
    quadraticInfinityLocalDeckHom_generic n (1 : K) one_ne_zero,
    quadraticInfinityLocalDeckHom_generic n (1 : K) one_ne_zero,
    quadraticInfinityLocalDeckHom_generic n (1 : K) one_ne_zero]
  exact quadraticASGenericDeckGenerator_fourfold n (1 : K) one_ne_zero _

noncomputable def quadraticInfinityLocalDeckEquiv (n : ℕ) :
    QuadraticInfinityLocalRing K n ≃ₐ[K] QuadraticInfinityLocalRing K n :=
  AlgEquiv.ofAlgHom (quadraticInfinityLocalDeckHom n)
    ((quadraticInfinityLocalDeckHom n).comp
      ((quadraticInfinityLocalDeckHom n).comp (quadraticInfinityLocalDeckHom n)))
    (by
      apply AlgHom.ext
      intro x
      change quadraticInfinityLocalDeckHom n (quadraticInfinityLocalDeckHom n
        (quadraticInfinityLocalDeckHom n (quadraticInfinityLocalDeckHom n x))) = x
      exact quadraticInfinityLocalDeckHom_fourfold n x)
    (by
      apply AlgHom.ext
      intro x
      change quadraticInfinityLocalDeckHom n (quadraticInfinityLocalDeckHom n
        (quadraticInfinityLocalDeckHom n (quadraticInfinityLocalDeckHom n x))) = x
      exact quadraticInfinityLocalDeckHom_fourfold n x)

theorem quadraticInfinityLocalDeckEquiv_apply (n : ℕ) (x : QuadraticInfinityLocalRing K n) :
    quadraticInfinityLocalDeckEquiv n x = quadraticInfinityLocalDeckHom n x := rfl

theorem quadraticInfinityLocalDeckEquiv_generic (n : ℕ) (a : K) (ha : a ≠ 0)
    (x : QuadraticInfinityLocalRing K n) :
    quadraticInfinityLocalEmbedding n (quadraticInfinityLocalDeckEquiv n x) =
      quadraticASGenericDeckGenerator n a ha (quadraticInfinityLocalEmbedding n x) :=
  quadraticInfinityLocalDeckHom_generic n a ha x

theorem quadraticInfinityLocalDeckEquiv_Z (n : ℕ) :
    quadraticInfinityLocalDeckEquiv (K := K) n (quadraticInfinityLocalZ n) = quadraticInfinityLocalShiftZ n :=
  quadraticInfinityLocalDeckHom_Z n

theorem quadraticInfinityLocalDeckEquiv_W (n : ℕ) :
    quadraticInfinityLocalDeckEquiv (K := K) n (quadraticInfinityLocalW n) = quadraticInfinityLocalShiftW n :=
  quadraticInfinityLocalDeckHom_W n

theorem quadraticInfinityLocalDeckEquiv_square_Z (n : ℕ) :
    quadraticInfinityLocalDeckEquiv (K := K) n
      (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalZ n)) = quadraticInfinityLocalZ n := by
  apply quadraticInfinityLocalEmbedding_injective n
  rw [quadraticInfinityLocalDeckEquiv_generic n (1 : K) one_ne_zero,
    quadraticInfinityLocalDeckEquiv_generic n (1 : K) one_ne_zero,
    quadraticInfinityLocalEmbedding_Z, quadraticASGenericDeckGenerator_square_Z]

theorem quadraticInfinityLocalDeckEquiv_square_W (n : ℕ) :
    quadraticInfinityLocalDeckEquiv (K := K) n
      (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalW n)) =
      quadraticInfinityLocalW n + quadraticInfinityLocalZ n ^ (h n + 1) := by
  apply quadraticInfinityLocalEmbedding_injective n
  rw [quadraticInfinityLocalDeckEquiv_generic n (1 : K) one_ne_zero,
    quadraticInfinityLocalDeckEquiv_generic n (1 : K) one_ne_zero,
    quadraticInfinityLocalEmbedding_W, quadraticASGenericDeckGenerator_square_W,
    map_add, map_pow, quadraticInfinityLocalEmbedding_Z, quadraticInfinityLocalEmbedding_W]

theorem quadraticInfinityLocalDeckEquiv_fourth (n : ℕ) :
    quadraticInfinityLocalDeckEquiv (K := K) n ^ 4 = 1 := by
  ext x
  exact quadraticInfinityLocalDeckHom_fourfold n x

omit [CharP K 2] in
theorem quadraticInfinityLocalZ_ne_zero (n : ℕ) : quadraticInfinityLocalZ (K := K) n ≠ 0 := by
  intro hh
  have hv := quadraticInfinityLocalZ_addVal (K := K) n
  rw [hh, IsDiscreteValuationRing.addVal_zero] at hv
  exact ENat.top_ne_coe 2 hv

theorem quadraticInfinityLocalDeckEquiv_square_ne_one (n : ℕ) :
    quadraticInfinityLocalDeckEquiv (K := K) n ^ 2 ≠ 1 := by
  intro hh
  have hw := congrArg (fun σ : QuadraticInfinityLocalRing K n ≃ₐ[K] QuadraticInfinityLocalRing K n =>
    σ (quadraticInfinityLocalW n)) hh
  change quadraticInfinityLocalDeckEquiv n
    (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalW n)) = quadraticInfinityLocalW n at hw
  rw [quadraticInfinityLocalDeckEquiv_square_W, add_eq_left] at hw
  exact pow_ne_zero _ (quadraticInfinityLocalZ_ne_zero n) hw

theorem quadraticInfinityLocalDeckEquiv_reduction (n : ℕ) (x : QuadraticInfinityLocalRing K n) :
    quadraticInfinityLocalReduction n (quadraticInfinityLocalDeckEquiv n x) =
      quadraticInfinityLocalReduction n x := by
  have hh : (quadraticInfinityLocalReductionAlgHom (K := K) n).comp (quadraticInfinityLocalDeckHom n) =
      quadraticInfinityLocalReductionAlgHom n := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (quadraticInfinityIdeal (K := K) n).primeCompl
    apply RingHom.ext
    intro y
    change quadraticInfinityLocalReduction n (quadraticInfinityLocalDeckHom n (algebraMap _ _ y)) =
      quadraticInfinityLocalReduction n (algebraMap _ _ y)
    rw [quadraticInfinityLocalDeckHom_base, quadraticInfinityLocalReduction_base]
    exact congrArg (fun f : QuadraticInfinityAlgebra K n →ₐ[K] K => f y)
      (quadraticInfinityShiftChartMap_reduction n)
  exact congrArg (fun f : QuadraticInfinityLocalRing K n →ₐ[K] K => f x) hh

end Suzuki
