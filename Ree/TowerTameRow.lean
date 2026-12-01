/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerTameRowAuxiliaries
public import Ree.TowerInvolutionRow

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K]

def tameRowWeights (n : ℕ) (a : K) : Fin 7 → K :=
  ![1, a, a ^ (3 * h n + 1), a ^ (3 * h n + 2), a ^ (3 * h n + 3),
    a ^ (6 * h n + 3), a ^ (6 * h n + 4)]

theorem involutionRow_tame [CharP K 3] (n : ℕ) (S a : K) (x : Coordinates K)
    (ha : a ^ q n = a) (hx : IsSolution n S x) :
    involutionRow n (tame n a x) =
      Matrix.vecMul (involutionRow n x) (Matrix.diagonal (tameRowWeights n a)) := by
  unfold involutionRow
  rw [auxiliary₁_tame n a x ha, auxiliary₂_tame n a x ha, auxiliary₃_tame n a x ha,
    auxiliary₆_tame n S a x ha hx, auxiliary₈_tame n S a x ha hx]
  funext i
  rw [Matrix.vecMul_diagonal]
  fin_cases i <;> simp [tameRowWeights, tame, mul_comm]

end Ree.CoordinateChange
