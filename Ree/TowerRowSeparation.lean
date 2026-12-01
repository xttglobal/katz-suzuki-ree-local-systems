/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerInvolutionRow
public import Ree.TowerCoordinateTransport

@[expose] public section

namespace Ree.CoordinateChange

variable {K L : Type*} [Field K] [Field L]

theorem map_involutionRow (f : K →+* L) (n : ℕ) (x : Coordinates K) :
    involutionRow n (mapCoordinates f x) = fun i => f (involutionRow n x i) := by
  funext i
  fin_cases i <;>
    simp [involutionRow, mapCoordinates, auxiliary₈, auxiliary₇, auxiliary₆,
      auxiliary₅, auxiliary₄, auxiliaryV, auxiliary₃, auxiliary₂, auxiliary₁,
      map_one, map_neg, map_add, map_sub, map_mul, map_pow]

variable [CharP K 3]

theorem coordinates_eq_of_involutionRow_eq (n : ℕ) (S T : K) (x y : Coordinates K)
    (hx : IsSolution n S x) (hy : IsSolution n T y)
    (he : involutionRow n x = involutionRow n y) : x = y := by
  have hR : x.R = y.R := by
    have hi := congrFun he (1 : Fin 7)
    simpa [involutionRow] using hi
  have hA : auxiliary₁ n x = auxiliary₁ n y := congrFun he (2 : Fin 7)
  have hB : auxiliary₂ n x = auxiliary₂ n y := by
    have hi := congrFun he (3 : Fin 7)
    simpa [involutionRow] using hi
  have hU : x.U = y.U := by
    have hp := congrArg (fun z : K => z ^ h n) hA
    rw [auxiliary₁_pow_h n S x hx, auxiliary₁_pow_h n T y hy, hR] at hp
    linear_combination -hp
  have hV : x.V = y.V := by
    have hp := congrArg (fun z : K => z ^ h n) hB
    rw [auxiliary₂_pow_h n S x hx, auxiliary₂_pow_h n T y hy, hR, hU] at hp
    linear_combination -hp
  exact Coordinates.ext hR hU hV

/-- The first component fixes the scalar; the remaining functions recover the triple. -/
theorem coordinates_eq_of_involutionRow_smul (n : ℕ) (S T : K)
    (x y : Coordinates K) (hx : IsSolution n S x) (hy : IsSolution n T y)
    (c : K) (he : involutionRow n x = c • involutionRow n y) : c = 1 ∧ x = y := by
  have hc : c = 1 := by
    have hi := congrFun he (0 : Fin 7)
    simpa [involutionRow] using hi.symm
  refine ⟨hc, coordinates_eq_of_involutionRow_eq n S T x y hx hy ?_⟩
  simpa only [hc, one_smul] using he

end Ree.CoordinateChange
