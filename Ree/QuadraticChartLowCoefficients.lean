/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.QuadraticChartCoefficientBounds

namespace Ree
open Polynomial
set_option autoImplicit false
variable {K : Type*} [Field K] [CharP K 3]

theorem quadraticChartBlock_coeff_zero (s c b : K) (j k N t i : ℕ) (hi : i < k) :
    (quadraticChartBlock s c b j k N t).coeff i = 0 := by
  let p : K[X] := C (c ^ k) + C (b ^ k) * X ^ k
  let Q := C (s ^ j * b ^ k) *
    (∑ r ∈ Finset.range N, p ^ r * C (c ^ k) ^ (N - 1 - r)) * (C c + C b * X) ^ t
  have he : p - C (c ^ k) = C (b ^ k) * X ^ k := by dsimp [p]; ring
  have hfactor : quadraticChartBlock s c b j k N t = X ^ k * Q := by
    change C (s ^ j) * (p ^ N - C (c ^ k) ^ N) * (C c + C b * X) ^ t = _
    rw [← (Commute.all p (C (c ^ k))).mul_geom_sum₂ N, he]
    dsimp only [Q]
    rw [map_mul]
    ring
  rw [hfactor, coeff_X_pow_mul', if_neg (not_le_of_gt hi)]

theorem quadraticChartRemainder_coeff_zero {n : ℕ} (hn : 1 ≤ n) (s c b : K)
    (i : ℕ) (hi : i ≤ 2) : (quadraticChartRemainder n s c b).coeff i = 0 := by
  have hh := h_ge_three hn
  have hq := three_h_le_q n
  simp only [quadraticChartRemainder, coeff_sub,
    quadraticChartBlock_coeff_zero s c b _ _ _ _ i (show i < q n by omega),
    quadraticChartBlock_coeff_zero s c b _ _ _ _ i (show i < 3 * h n by omega),
    quadraticChartBlock_coeff_zero s c b _ _ _ _ i (show i < h n by omega), sub_self, sub_zero]

end Ree
