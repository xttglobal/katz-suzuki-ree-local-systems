/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.Parameters
import Ree.CharThree
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic

/- The full recentering polar correction from the original Lang
equation, the linear term and the quadratic term. -/
namespace Ree
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero G]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem recenterPhaseCorrection_small (v : Valuation K G) (n : ℕ)
    (s r gamma phi0 phi1 L Q : K) (hr : r ^ q n + r = -s)
    (ht : v (phi0 - phi1 - L + Q) < 1)
    (hl : v (L - (-gamma * s ^ h n + gamma * r ^ h n)) < 1)
    (hq : v (Q - gamma * s ^ h n) < 1) :
    v (phi0 - phi1 + gamma * r ^ (q n * h n)) < 1 := by
  have hsr0 : s + r = -r ^ q n := by linear_combination hr
  have hsr : s ^ h n + r ^ h n = -r ^ (q n * h n) := by
    have hh : Odd (h n) := Odd.pow (by decide : Odd (3 : ℕ))
    have hf : (s + r) ^ h n = s ^ h n + r ^ h n := by
      simp only [h, add_pow_char_pow]
    rw [← hf, hsr0, hh.neg_pow, ← pow_mul]
  have he : phi0 - phi1 + gamma * r ^ (q n * h n) =
      (phi0 - phi1 - L + Q) + (L - (-gamma * s ^ h n + gamma * r ^ h n)) -
      (Q - gamma * s ^ h n) := by
    linear_combination gamma * hsr - gamma * s ^ h n * (two_eq_neg_one (k := K))
  rw [he]
  exact v.map_sub_lt (v.map_add_lt ht hl) hq

end Ree
