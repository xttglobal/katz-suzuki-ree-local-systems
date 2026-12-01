/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelRepresentation

@[expose] public noncomputable section

/-! # Character of the concrete Ree Borel representation

The tame-coordinate permutation reduces the trace to the sum of the twisted
wild characters. The bijective central weight reduces the remaining sum to
the elementary additive-character sum over nonzero field elements.
-/

namespace Ree

open Representation ThreeGroup Module
open scoped Classical

variable (n : ℕ) {E : Type} [Field E] [Fintype (ReeField n)]
  (ψ : AddChar (ReeField n) E)

theorem borelRepresentation_character_twists (g : BorelGroup n) :
    (borelRepresentation n ψ).character g =
      if g.right = 1 then
        ∑ u : (ReeField n)ˣ, (wildRepresentation n ψ 1).character
          (scale (u : ReeField n) g.left) else 0 := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace E
    (Pi.basisFun E ((ReeField n)ˣ × ReeField n))]
  by_cases ht : g.right = 1
  · rw [if_pos ht]
    simp_rw [Representation.character, LinearMap.trace_eq_matrix_trace E (Pi.basisFun E (ReeField n))]
    simp [Matrix.trace, Fintype.sum_prod_type, borelRepresentation_apply,
      wildRepresentation_apply, ht, Pi.single_apply]
  · rw [if_neg ht]
    simp [Matrix.trace, Fintype.sum_prod_type, borelRepresentation_apply, ht,
      mul_eq_left]

theorem addChar_sum_units_mul (hψ : ψ.IsPrimitive) (c : ReeField n) (hc : c ≠ 0) :
    ∑ u : (ReeField n)ˣ, ψ ((u : ReeField n) * c) = -1 := by
  have hall : ∑ x : ReeField n, ψ (x*c) = 0 := by
    simpa [mul_comm] using AddChar.sum_eq_zero_of_ne_one (hψ hc)
  calc
    _ = ∑ x ∈ Finset.univ.erase (0 : ReeField n), ψ (x*c) := by
      apply Finset.sum_bij (fun (u : (ReeField n)ˣ) _ => (u : ReeField n))
      · intro u _
        simp [u.ne_zero]
      · intro u _ v _ huv
        exact Units.ext huv
      · intro x hx
        exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
      · intro u _
        rfl
    _ = _ := by rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), hall]; simp

theorem borelRepresentation_character (hψ : ψ.IsPrimitive) (g : BorelGroup n) :
    (borelRepresentation n ψ).character g =
      if g.right = 1 ∧ g.left.A = 0 ∧ g.left.B = 0 then
        if g.left.C = 0 then (q n : E) * ((q n : E)-1) else -(q n : E)
      else 0 := by
  have hcard : Fintype.card (ReeField n) = q n := by
    rw [Fintype.card_eq_nat_card, reeField_card]
  rw [borelRepresentation_character_twists]
  by_cases ht : g.right = 1
  · rw [if_pos ht]
    have hpoint (u : (ReeField n)ˣ) :
        (wildRepresentation n ψ 1).character (scale (u : ReeField n) g.left) =
          if g.left.A = 0 ∧ g.left.B = 0 then
            (q n : E) * ψ ((u : ReeField n) ^ (2*h n+1) * g.left.C) else 0 := by
      rw [wildRepresentation_character n ψ 1 hψ one_ne_zero]
      simp [hcard, u.ne_zero]
    simp_rw [hpoint]
    by_cases hp : g.left.A = 0 ∧ g.left.B = 0
    · simp only [hp, ht, true_and, if_true]
      rw [← Finset.mul_sum]
      have hweight : (∑ u : (ReeField n)ˣ,
          ψ ((u : ReeField n) ^ (2*h n+1) * g.left.C)) =
          ∑ u : (ReeField n)ˣ, ψ ((u : ReeField n) * g.left.C) := by
        simpa only [Units.val_pow_eq_pow_val] using
          Function.Bijective.sum_comp (centralWeight_bijective n)
            (fun u : (ReeField n)ˣ => ψ ((u : ReeField n) * g.left.C))
      rw [hweight]
      by_cases hc : g.left.C = 0
      · simp [hc, Fintype.card_units, hcard, Nat.cast_sub (q_pos n)]
      · rw [if_neg hc, addChar_sum_units_mul n ψ hψ _ hc]
        ring
    · simp [hp, ht]
  · simp [ht]

end Ree
