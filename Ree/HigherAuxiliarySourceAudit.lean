/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerHigherAuxiliaries
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! A corrected h-power identity and explicit counterexamples to three
incompatible formulas in Eid–Duursma, arXiv v1. These points lie in the
prime field, with n=1 (q=27), so no exceptional q=3 case is used. -/

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem auxiliary₆_pow_h (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₆ n x ^ h n = x.R ^ h n * auxiliary₄ n x + auxiliary₂ n x + auxiliary₇ n x := by
  have hp (a b : K) : (a + b) ^ h n = a ^ h n + b ^ h n :=
    (iterateFrobenius K 3 n).map_add _ _
  have hm (a b : K) : (a - b) ^ h n = a ^ h n - b ^ h n :=
    (iterateFrobenius K 3 n).map_sub _ _
  rw [auxiliary₆, hp, hm, mul_pow]
  simp only [← pow_mul]
  rw [show (3 * h n) * h n = q n by rw [q_eq]; ring]
  have hv : auxiliaryV n x ^ q n = auxiliaryV n x +
      (auxiliary₃ n x - x.R ^ 2 * auxiliary₁ n x) ^ h n * S := by
    have := auxiliaryV_equation n S x hx; unfold lang at this; linear_combination this
  have h2 : auxiliary₂ n x ^ q n = auxiliary₂ n x + x.U ^ (3 * h n) * S := by
    have := auxiliary₂_equation n S x hx; unfold lang at this; linear_combination this
  have h4 : auxiliary₄ n x ^ q n = auxiliary₄ n x +
      (auxiliary₂ n x - x.R * auxiliary₁ n x) ^ h n * S := by
    have := auxiliary₄_equation n S x hx; unfold lang at this; linear_combination this
  rw [hv, h2, h4, auxiliary₇]
  have hthree : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have he : (auxiliary₃ n x - x.R ^ 2 * auxiliary₁ n x) +
      x.R * (auxiliary₂ n x - x.R * auxiliary₁ n x) = x.U ^ 3 := by
    have hc := auxiliary_cubic_identity n S x hx
    linear_combination hc - (x.R ^ 2 * auxiliary₁ n x) * hthree
  have heh : (auxiliary₃ n x - x.R ^ 2 * auxiliary₁ n x) ^ h n +
      x.R ^ h n * (auxiliary₂ n x - x.R * auxiliary₁ n x) ^ h n = x.U ^ (3 * h n) := by
    simpa only [hp, mul_pow, ← pow_mul] using congrArg (fun a : K => a ^ h n) he
  linear_combination S * heh - auxiliary₂ n x * hthree

namespace EidDuursmaCounterexamples

def pointA : Coordinates (ZMod 3) := ⟨0, 0, 1⟩
def pointB : Coordinates (ZMod 3) := ⟨1, 0, 0⟩

theorem pointA_solution : IsSolution 1 0 pointA := by
  norm_num [IsSolution, lang, pointA, q, h]

theorem pointB_solution : IsSolution 1 0 pointB := by
  norm_num [IsSolution, lang, pointB, q, h]

/-- Equation (4.9)'s w1 subscript conflicts with Appendix (A.57)'s w2. -/
theorem printed_w5_conflict : ∃ x : Coordinates (ZMod 3), IsSolution 1 0 x ∧
    x.U * auxiliary₃ 1 x ^ h 1 - x.V * auxiliary₁ 1 x ^ h 1 ≠ auxiliary₅ 1 x := by
  refine ⟨pointA, pointA_solution, ?_⟩
  norm_num [pointA, auxiliary₅, auxiliary₃, auxiliary₂, auxiliary₁, h]

/-- Equation (5.4) omits w2 from the h-power relation. -/
theorem printed_w7_conflict : ∃ x : Coordinates (ZMod 3), IsSolution 1 0 x ∧
    auxiliary₇ 1 x ≠ auxiliary₆ 1 x ^ h 1 - x.R ^ h 1 * auxiliary₄ 1 x := by
  refine ⟨pointA, pointA_solution, ?_⟩
  norm_num [pointA, auxiliary₇, auxiliary₆, auxiliary₄, auxiliaryV,
    auxiliary₃, auxiliary₂, auxiliary₁, h]
  decide

/-- Equation (4.12)'s w6 subscript conflicts with the w8 identity in (5.3). -/
theorem printed_w8_conflict : ∃ x : Coordinates (ZMod 3), IsSolution 1 0 x ∧
    auxiliary₆ 1 x ^ (3 * h 1) + x.R * auxiliary₇ 1 x ^ (3 * h 1) ≠
      auxiliary₂ 1 x ^ 2 - x.R * auxiliary₆ 1 x - auxiliary₁ 1 x * auxiliary₃ 1 x := by
  refine ⟨pointB, pointB_solution, ?_⟩
  norm_num [pointB, auxiliary₇, auxiliary₆, auxiliary₄, auxiliaryV,
    auxiliary₃, auxiliary₂, auxiliary₁, h]
  decide

end EidDuursmaCounterexamples
end Ree.CoordinateChange
