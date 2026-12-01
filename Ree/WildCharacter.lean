/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.WildRepresentation
public import Mathlib.RepresentationTheory.Character

@[expose] public noncomputable section

/-! # Character of the explicit degree-q wild representation

Translations without fixed coordinates have trace zero. On Q, summing the
distinct chart characters vanishes away from the centre. This computes the
character of a constructed representation, without invoking a character table.
-/

namespace Ree

open ThreeGroup Representation Module
open scoped Classical

variable {k E : Type} [Field k] [CharP k 3] [Fintype k] [Field E]
  (n : ℕ) (ψ : AddChar k E) (lam : k)

theorem wildRepresentation_character_sum (g : ThreeGroup n k) :
    (wildRepresentation n ψ lam).character g =
      if g.A = 0 then ∑ x : k, ψ (lam * (g.C + 2 * x ^ h n * g.B)) else 0 := by
  rw [Representation.character,
    LinearMap.trace_eq_matrix_trace E (Pi.basisFun E k)]
  by_cases ha : g.A = 0
  · simp [Matrix.trace, wildRepresentation_apply,
      wildPhase, ha]
  · simp [Matrix.trace, wildRepresentation_apply,
      wildPhase, ha, add_eq_left]

theorem wildRepresentation_character (hψ : ψ.IsPrimitive) (hlam : lam ≠ 0)
    (g : ThreeGroup n k) :
    (wildRepresentation n ψ lam).character g =
      if g.A = 0 ∧ g.B = 0 then (Fintype.card k : E) * ψ (lam * g.C) else 0 := by
  rw [wildRepresentation_character_sum]
  by_cases ha : g.A = 0
  · rw [if_pos ha]
    by_cases hb : g.B = 0
    · simp [ha, hb]
    · rw [if_neg (by simp [hb])]
      have hnonzero : lam * (2 * g.B) ≠ 0 := by
        exact mul_ne_zero hlam (mul_ne_zero
          (by rw [two_eq_neg_one]; exact neg_ne_zero.mpr one_ne_zero) hb)
      have hsum : ∑ x : k, ψ (lam * (2 * g.B) * x ^ h n) = 0 := by
        change (∑ x : k, (ψ.mulShift (lam * (2 * g.B))) (x ^ h n)) = 0
        rw [Function.Bijective.sum_comp (powH_bijective n) _]
        exact AddChar.sum_eq_zero_of_ne_one (hψ hnonzero)
      calc
        (∑ x : k, ψ (lam * (g.C + 2 * x ^ h n * g.B))) =
            ∑ x : k, ψ (lam * g.C) * ψ (lam * (2 * g.B) * x ^ h n) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← ψ.map_add_eq_mul]
          congr 1
          ring
        _ = ψ (lam * g.C) * ∑ x : k, ψ (lam * (2 * g.B) * x ^ h n) :=
          (Finset.mul_sum ..).symm
        _ = 0 := by rw [hsum, mul_zero]
  · simp [ha]

end Ree
