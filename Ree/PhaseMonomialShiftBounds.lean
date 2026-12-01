/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseMonomialShiftBlocks
import Ladic.ValuationFrobeniusBlockShift
import Mathlib.Tactic

/- Uniform bounds for all source recentering remainders, retaining the
quadratic term and bounding every later term without degree truncation. -/
namespace Ree
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero G]

theorem phase_D_shift_bound (v : Valuation K G) (n : ℕ) (w d : K)
    (hw : v w = 1) (hd : v d ≤ 1) :
    v ((w + d) ^ D n - w ^ (D n - 1) * (w + d)) ≤ v d ^ q n := by
  rw [phase_D_shift_remainder]
  simpa only [pow_one] using Ladic.valuation_frobenius_block_shift_le v (q n - 1) (q n) 1 w d hw hd

theorem phase_m_shift_bound (v : Valuation K G) (n : ℕ) (w d : K)
    (hw : v w = 1) (hd : v d ≤ 1) :
    v ((w + d) ^ m n - w ^ (m n - 2) * (w + d) ^ 2) ≤ v d ^ (3 * h n) := by
  rw [phase_m_shift_remainder]
  exact Ladic.valuation_frobenius_block_shift_le v (q n - h n - 1) (3 * h n) 2 w d hw hd

theorem phase_l_shift_bound (v : Valuation K G) (n : ℕ) (w d : K)
    (hw : v w = 1) (hd : v d ≤ 1) :
    v ((w + d) ^ l n - w ^ (l n - 1) * (w + d)) ≤ v d ^ h n := by
  rw [phase_l_shift_remainder]
  simpa only [pow_one] using Ladic.valuation_frobenius_block_shift_le v
    (2 * q n - 3 * h n - 1) (h n) 1 w d hw hd

theorem phase_e_shift_bound (v : Valuation K G) (n : ℕ) (w d : K)
    (hw : v w = 1) (hd : v d ≤ 1) :
    v ((w + d) ^ e n - w ^ (e n - 1) * (w + d)) ≤ v d ^ (3 * h n) := by
  rw [phase_e_shift_remainder]
  simpa only [pow_one] using Ladic.valuation_frobenius_block_shift_le v (h n - 1) (3 * h n) 1 w d hw hd

end Ree
