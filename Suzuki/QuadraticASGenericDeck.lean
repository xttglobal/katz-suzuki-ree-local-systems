/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticASFunctionField
import Suzuki.FractionAutomorphism

/-! The faithful cyclic action on the affine cover extends to its
generic field. The extension retains the affine coordinate formulas.
-/

namespace Suzuki

variable {K : Type*} [Field K]

attribute [local instance] quadraticASAffine_isDomain quadraticASGenericField

noncomputable def quadraticASGenericAutHom (n : ℕ) :
    (ASAlgebra (quadraticASPolynomial (K := K) n) ≃ₐ[K] ASAlgebra (quadraticASPolynomial (K := K) n)) →*
      (QuadraticASGeneric K n ≃ₐ[K] QuadraticASGeneric K n) :=
  (AlgEquiv.autCongr (quadraticASAffineFractionEquiv n)).toMonoidHom.comp
    (fractionAlgAutHom (F := FractionRing (ASAlgebra (quadraticASPolynomial (K := K) n))))

theorem quadraticASGenericAutHom_injective (n : ℕ) :
    Function.Injective (quadraticASGenericAutHom (K := K) n) :=
  (AlgEquiv.autCongr (quadraticASAffineFractionEquiv n)).injective.comp fractionAlgAutHom_injective

theorem quadraticASGenericAutHom_base (n : ℕ)
    (σ : ASAlgebra (quadraticASPolynomial (K := K) n) ≃ₐ[K] ASAlgebra (quadraticASPolynomial (K := K) n))
    (x : ASAlgebra (quadraticASPolynomial (K := K) n)) :
    quadraticASGenericAutHom n σ (quadraticASAffineGenericMap n x) =
      quadraticASAffineGenericMap n (σ x) := by
  change quadraticASAffineFractionEquiv n
    (fractionAlgAutHom σ ((quadraticASAffineFractionEquiv n).symm (quadraticASAffineGenericMap n x))) = _
  rw [← quadraticASAffineFractionMap_base n x]
  change quadraticASAffineFractionEquiv n
    (fractionAlgAutHom σ ((quadraticASAffineFractionEquiv n).symm
      (quadraticASAffineFractionEquiv n (algebraMap _ _ x)))) = _
  rw [AlgEquiv.symm_apply_apply, fractionAlgAutHom_base]
  exact quadraticASAffineFractionMap_base n (σ x)

variable [CharP K 2]

noncomputable def quadraticASGenericCyclicAction (n : ℕ) (a : K) (ha : a ≠ 0) :
    Multiplicative (ZMod 4) →* (QuadraticASGeneric K n ≃ₐ[K] QuadraticASGeneric K n) :=
  (quadraticASGenericAutHom n).comp (quadraticASCyclicAction n a ha)

theorem quadraticASGenericCyclicAction_injective (n : ℕ) (a : K) (ha : a ≠ 0) :
    Function.Injective (quadraticASGenericCyclicAction n a ha) :=
  (quadraticASGenericAutHom_injective n).comp (quadraticASCyclicAction_injective n a ha)

noncomputable def quadraticASGenericDeckGenerator (n : ℕ) (a : K) (ha : a ≠ 0) :
    QuadraticASGeneric K n ≃ₐ[K] QuadraticASGeneric K n :=
  quadraticASGenericAutHom n (quadraticASDeckGenerator n a ha)

theorem quadraticASGenericDeckGenerator_U (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha (quadraticASGenericU n) = quadraticASGenericU n + 1 := by
  rw [← quadraticASAffineGenericMap_U]
  change quadraticASGenericAutHom n (quadraticASDeckGenerator n a ha) _ = _
  rw [quadraticASGenericAutHom_base, quadraticASDeckGenerator_U, map_add, map_one]

theorem quadraticASGenericDeckGenerator_V (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha (quadraticASGenericV n) =
      quadraticASGenericV n + quadraticASGenericU n ^ h n := by
  rw [← quadraticASAffineGenericMap_V]
  change quadraticASGenericAutHom n (quadraticASDeckGenerator n a ha) _ = _
  rw [quadraticASGenericAutHom_base, quadraticASDeckGenerator_V, map_add, map_pow,
    quadraticASAffineGenericMap_U]

theorem quadraticASGenericDeckGenerator_square_U (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha
      (quadraticASGenericDeckGenerator n a ha (quadraticASGenericU n)) = quadraticASGenericU n := by
  rw [quadraticASGenericDeckGenerator_U, map_add, map_one, quadraticASGenericDeckGenerator_U,
    CharTwo.add_cancel_right]

theorem quadraticASGenericDeckGenerator_square_V (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha
      (quadraticASGenericDeckGenerator n a ha (quadraticASGenericV n)) = quadraticASGenericV n + 1 := by
  rw [quadraticASGenericDeckGenerator_V, map_add, map_pow, quadraticASGenericDeckGenerator_V,
    quadraticASGenericDeckGenerator_U, h, add_pow_char_pow, one_pow,
    ← add_assoc, CharTwo.add_cancel_right]

theorem quadraticASGenericDeckGenerator_fourth (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha ^ 4 = 1 := by
  change quadraticASGenericAutHom n (quadraticASDeckGenerator n a ha) ^ 4 = 1
  rw [← map_pow, quadraticASDeckGenerator_fourth, map_one]

theorem quadraticASGenericDeckGenerator_square_ne_one (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha ^ 2 ≠ 1 := by
  change quadraticASGenericAutHom n (quadraticASDeckGenerator n a ha) ^ 2 ≠ 1
  rw [← map_pow, ← map_one (quadraticASGenericAutHom n),
    ne_eq, (quadraticASGenericAutHom_injective n).eq_iff]
  exact quadraticASDeckGenerator_square_ne_one n a ha

set_option maxRecDepth 2000 in
theorem quadraticASGenericDeckGenerator_fourfold (n : ℕ) (a : K) (ha : a ≠ 0)
    (x : QuadraticASGeneric K n) :
    quadraticASGenericDeckGenerator n a ha (quadraticASGenericDeckGenerator n a ha
      (quadraticASGenericDeckGenerator n a ha (quadraticASGenericDeckGenerator n a ha x))) = x :=
  algEquiv_fourfold_of_pow_four_eq_one (R := K) (A := QuadraticASGeneric K n)
    (quadraticASGenericDeckGenerator n a ha) (quadraticASGenericDeckGenerator_fourth n a ha) x

end Suzuki
