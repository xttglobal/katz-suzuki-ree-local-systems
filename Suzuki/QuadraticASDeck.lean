/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticASPresentation
import Suzuki.WittDeckGenerator

/-! The cyclic deck action transported to the explicit Artin–Schreier
curve. Its generator acts by `u↦u+1`, `v↦v+u^h`.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def quadraticASU (n : ℕ) : ASAlgebra (quadraticASPolynomial (K := K) n) :=
  algebraMap K[X] _ X

noncomputable def quadraticASV (n : ℕ) : ASAlgebra (quadraticASPolynomial (K := K) n) :=
  asGenerator _

noncomputable def quadraticASDeckAction (n : ℕ) (a : K) (ha : a ≠ 0) :
    Multiplicative (W₂ (ZMod 2)) →*
      (ASAlgebra (quadraticASPolynomial (K := K) n) ≃ₐ[K] ASAlgebra (quadraticASPolynomial (K := K) n)) :=
  (AlgEquiv.autCongr (quadraticASPresentation n a ha)).toMonoidHom.comp
    ((AlgEquiv.restrictScalarsHom K).comp (wittDeckAction (Q n (C a * X))))

theorem quadraticASDeckAction_injective (n : ℕ) (a : K) (ha : a ≠ 0) :
    Function.Injective (quadraticASDeckAction n a ha) :=
  (AlgEquiv.autCongr (quadraticASPresentation n a ha)).injective.comp
    ((AlgEquiv.restrictScalarsHom_injective K).comp (wittDeckAction_injective _))

noncomputable def quadraticASCyclicAction (n : ℕ) (a : K) (ha : a ≠ 0) :
    Multiplicative (ZMod 4) →*
      (ASAlgebra (quadraticASPolynomial (K := K) n) ≃ₐ[K] ASAlgebra (quadraticASPolynomial (K := K) n)) :=
  (quadraticASDeckAction n a ha).comp wittCyclicGroupEquiv.toMonoidHom

theorem quadraticASCyclicAction_injective (n : ℕ) (a : K) (ha : a ≠ 0) :
    Function.Injective (quadraticASCyclicAction n a ha) :=
  (quadraticASDeckAction_injective n a ha).comp wittCyclicGroupEquiv.injective

noncomputable def quadraticASDeckGenerator (n : ℕ) (a : K) (ha : a ≠ 0) :
    ASAlgebra (quadraticASPolynomial (K := K) n) ≃ₐ[K] ASAlgebra (quadraticASPolynomial (K := K) n) :=
  quadraticASDeckAction n a ha (Multiplicative.ofAdd (W₂.pair 1 0))

theorem quadraticASDeckGenerator_presentation (n : ℕ) (a : K) (ha : a ≠ 0)
    (x : WittAlgebra (Q n (C a * X))) :
    quadraticASDeckGenerator n a ha (quadraticASPresentation n a ha x) =
      quadraticASPresentation n a ha (wittDeckEquiv (Q n (C a * X)) (W₂.pair 1 0) x) := by
  change quadraticASPresentation n a ha
    (wittDeckEquiv (Q n (C a * X)) (W₂.pair 1 0)
      ((quadraticASPresentation n a ha).symm (quadraticASPresentation n a ha x))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem quadraticASDeckGenerator_U (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASDeckGenerator n a ha (quadraticASU n) = quadraticASU n + 1 := by
  rw [show quadraticASU n = quadraticASPresentation n a ha
      (wittGeneratorZero (Q n (C a * X))) from (quadraticASPresentation_zero n a ha).symm,
    quadraticASDeckGenerator_presentation, wittDeckGenerator_zero, map_add, map_one]

theorem quadraticASDeckGenerator_shiftedV (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASDeckGenerator n a ha
      (quadraticASV n + quadraticASU n ^ (h n + 1) + quadraticASU n ^ 2) =
      quadraticASV n + quadraticASU n ^ (h n + 1) + quadraticASU n ^ 2 + quadraticASU n := by
  have hv : quadraticASPresentation n a ha (wittGeneratorOne (Q n (C a * X))) =
      quadraticASV n + quadraticASU n ^ (h n + 1) + quadraticASU n ^ 2 := by
    rw [quadraticASPresentation_one]
    change quadraticASV n + algebraMap K[X] _ (X ^ (h n + 1) + X ^ 2) = _
    rw [map_add, map_pow, map_pow, ← add_assoc]
    rfl
  rw [← hv, quadraticASDeckGenerator_presentation, wittDeckGenerator_one, map_add,
    quadraticASPresentation_zero]
  rfl

theorem quadraticASDeckGenerator_V (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASDeckGenerator n a ha (quadraticASV n) = quadraticASV n + quadraticASU n ^ h n := by
  have hh := quadraticASDeckGenerator_shiftedV n a ha
  rw [map_add, map_add, map_pow, map_pow, quadraticASDeckGenerator_U] at hh
  have hp : (quadraticASU (K := K) n + 1) ^ (h n + 1) =
      quadraticASU n ^ (h n + 1) + quadraticASU n ^ h n + quadraticASU n + 1 := by
    rw [pow_succ, h, add_pow_char_pow, one_pow]
    ring
  rw [hp, CharTwo.add_sq, one_pow] at hh
  linear_combination (norm := ring_nf) hh
  simp [CharTwo.two_eq_zero]

theorem quadraticASDeckGenerator_square_U (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASDeckGenerator n a ha (quadraticASDeckGenerator n a ha (quadraticASU n)) =
      quadraticASU n := by
  rw [quadraticASDeckGenerator_U, map_add, map_one, quadraticASDeckGenerator_U,
    CharTwo.add_cancel_right]

theorem quadraticASDeckGenerator_square_V (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASDeckGenerator n a ha (quadraticASDeckGenerator n a ha (quadraticASV n)) =
      quadraticASV n + 1 := by
  rw [quadraticASDeckGenerator_V, map_add, map_pow, quadraticASDeckGenerator_V,
    quadraticASDeckGenerator_U, h, add_pow_char_pow, one_pow,
    ← add_assoc, CharTwo.add_cancel_right]

omit [CharP K 2] in
theorem quadraticAS_algHom_ext (n : ℕ) {B : Type*} [CommRing B] [Algebra K B]
    {f g : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] B}
    (hU : f (quadraticASU n) = g (quadraticASU n))
    (hV : f (quadraticASV n) = g (quadraticASV n)) : f = g := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    exact hU
  · exact hV

theorem quadraticASDeckGenerator_fourth (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASDeckGenerator n a ha ^ 4 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply quadraticAS_algHom_ext n
  · change quadraticASDeckGenerator n a ha (quadraticASDeckGenerator n a ha
      (quadraticASDeckGenerator n a ha (quadraticASDeckGenerator n a ha (quadraticASU n)))) = quadraticASU n
    rw [quadraticASDeckGenerator_square_U, quadraticASDeckGenerator_square_U]
  · change quadraticASDeckGenerator n a ha (quadraticASDeckGenerator n a ha
      (quadraticASDeckGenerator n a ha (quadraticASDeckGenerator n a ha (quadraticASV n)))) = quadraticASV n
    rw [quadraticASDeckGenerator_square_V, map_add, map_one, map_add, map_one,
      quadraticASDeckGenerator_square_V, CharTwo.add_cancel_right]

theorem quadraticASDeckGenerator_square_ne_one (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASDeckGenerator n a ha ^ 2 ≠ 1 := by
  intro hh
  have hv := congrArg (fun σ : ASAlgebra (quadraticASPolynomial (K := K) n) ≃ₐ[K]
    ASAlgebra (quadraticASPolynomial (K := K) n) => σ (quadraticASV n)) hh
  change quadraticASDeckGenerator n a ha (quadraticASDeckGenerator n a ha (quadraticASV n)) =
    quadraticASV n at hv
  rw [quadraticASDeckGenerator_square_V, add_eq_left] at hv
  exact one_ne_zero hv

end Suzuki
