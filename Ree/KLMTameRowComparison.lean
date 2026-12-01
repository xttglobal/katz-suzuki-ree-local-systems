/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerTameRow

@[expose] public noncomputable section

namespace Ree

open CoordinateChange

theorem klmTame_weights_cube (n : ℕ) (a : (ReeField n)ˣ) :
    (fun i => (klmTorusWeights n (thetaUnit n (thetaUnit n a)) i : ReeField n) ^ 3) =
      ![(a : ReeField n) ^ 2 * (reeTheta n a) ^ 3,
        (a : ReeField n) * (reeTheta n a) ^ 3, (a : ReeField n), 1,
        (a : ReeField n)⁻¹, ((a : ReeField n) * (reeTheta n a) ^ 3)⁻¹,
        ((a : ReeField n) ^ 2 * (reeTheta n a) ^ 3)⁻¹] := by
  have hp (z : ReeField n) : (z ^ 2) ^ 3 = (z ^ 3) ^ 2 := pow_right_comm z 2 3
  funext i
  fin_cases i <;> simp [klmTorusWeights, mul_pow, hp]

theorem tameRowWeights_klm_normalized (n : ℕ) (a : (ReeField n)ˣ) (i : Fin 7) :
    tameRowWeights n (a : ReeField n) i = (a : ReeField n) ^ (3 * h n + 2) *
      (klmTorusWeights n (thetaUnit n (thetaUnit n a⁻¹)) i : ReeField n) ^ 3 := by
  have he := congrFun (klmTame_weights_cube n a⁻¹) i
  rw [he]
  have ha : (a : ReeField n) ≠ 0 := a.ne_zero
  have hθ : reeTheta n (a : ReeField n) ≠ 0 := (map_ne_zero (reeTheta n)).mpr ha
  fin_cases i <;>
    simp [tameRowWeights, map_inv₀, inv_pow, mul_inv_rev] <;>
    field_simp [ha, hθ] <;> (try rw [reeTheta_apply]) <;> ring

end Ree
