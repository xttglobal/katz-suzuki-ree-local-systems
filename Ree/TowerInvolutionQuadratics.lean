/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerInvolutionCurve
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem auxiliary₃_product (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₃ n x = x.R * (auxiliary₂ n x + auxiliary₇ n x) + x.U * auxiliary₄ n x := by
  rw [auxiliary₄_quadratic n S x hx, auxiliary₇, auxiliaryV_quadratic n S x hx]
  have hthree : (3 : K) = 0 := CharP.cast_eq_zero K 3
  linear_combination auxiliary_cubic_identity n S x hx - x.R * auxiliary₂ n x * hthree

/-- Six low-degree relations from the classical auxiliary presentation,
derived without expanding any h-power definition. -/
theorem involution_quadratic_relations (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    (auxiliary₁₀ n x ^ 2 - auxiliary₆ n x * auxiliary₉ n x -
        auxiliary₅ n x * auxiliary₈ n x = 0) ∧
    (auxiliary₁₀ n x * auxiliary₉ n x - auxiliary₆ n x * auxiliary₃ n x +
        auxiliaryV n x * auxiliary₈ n x = 0) ∧
    (auxiliary₉ n x ^ 2 - auxiliary₁₀ n x * auxiliary₃ n x -
        auxiliary₄ n x * auxiliary₈ n x = 0) ∧
    (auxiliary₉ n x * auxiliary₄ n x - auxiliary₃ n x * auxiliary₇ n x -
        x.R * auxiliary₈ n x = 0) ∧
    (auxiliary₁₀ n x * (auxiliary₂ n x + auxiliary₇ n x) -
        auxiliary₉ n x * auxiliary₅ n x - x.V * auxiliary₈ n x = 0) ∧
    (auxiliary₃ n x * auxiliary₅ n x -
        auxiliary₉ n x * (auxiliary₂ n x + auxiliary₇ n x) - x.U * auxiliary₈ n x = 0) := by
  simp only [auxiliary₆_product n S x hx, auxiliary₉_product n S x hx,
    auxiliary₁₀_product n S x hx, auxiliary₈_polynomial n S x hx,
    auxiliary₃_product n S x hx, auxiliary₄_quadratic n S x hx,
    auxiliary₅_quadratic n S x hx, auxiliary₇, auxiliaryV_quadratic n S x hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf <;> reduce_mod_char! <;> ring

end Ree.CoordinateChange
