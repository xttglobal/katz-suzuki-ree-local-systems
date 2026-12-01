/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KLMPolynomialMatrix
public import Ree.TowerWildRow

@[expose] public noncomputable section

namespace Ree

open CoordinateChange

theorem klmWildRow_coefficients (n : ℕ) (r u v : ReeField n) :
    let f := frobenius (ReeField n) 3
    let F := r ^ (3 * h n)
    let p := auxiliary₁ n (Coordinates.mk r u v)
    let b := auxiliary₂ n (Coordinates.mk r u v)
    f (-reeTheta n r) = -F ∧
    f (u - reeTheta n r * r) = u ^ 3 - F * r ^ 3 ∧
    f ((reeTheta n r) ^ 2 * r - v) = F ^ 2 * r ^ 3 - v ^ 3 ∧
    f (reeTheta n (-reeTheta n r)) = -r ∧
    f (reeTheta n (u - reeTheta n r * r)) = -p ∧
    f (reeTheta n ((reeTheta n r) ^ 2 * r - v)) = r * p + b := by
  have hθ (a : ReeField n) : frobenius (ReeField n) 3 (reeTheta n a) = a ^ (3 * h n) := by
    rw [frobenius_def, reeTheta_apply, ← pow_mul]
    exact congrArg (fun m : ℕ => a ^ m) (Nat.mul_comm (h n) 3)
  have hθθ (a : ReeField n) : frobenius (ReeField n) 3 (reeTheta n (reeTheta n a)) = a :=
    reeTheta_twice_cube n a
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_neg, hθ]
  · rw [map_sub, map_mul, hθ]
    rfl
  · rw [map_sub, map_mul, map_pow, hθ]
    rfl
  · simp only [map_neg]
    rw [hθθ]
  · simp only [map_sub, map_mul]
    rw [hθθ, hθ, hθ]
    simp only [auxiliary₁]
    ring
  · simp only [map_sub, map_mul, map_pow]
    rw [hθθ, hθ, hθ]
    simp only [auxiliary₁, auxiliary₂]
    ring

end Ree
