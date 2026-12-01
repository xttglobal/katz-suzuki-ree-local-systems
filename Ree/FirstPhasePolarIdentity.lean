/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.FirstPhaseTruncationIdentity
import Mathlib.Tactic

/- The retained first-chart phase is exactly the source polar expression. -/
namespace Ree
set_option autoImplicit false
variable {K : Type*} [Field K] [CharP K 3]

theorem firstPhaseTruncation_polar_identity (n : ℕ) (s r zeta : K)
    (hs : s ≠ 0) (hr : r ^ q n + r = -s)
    (hz : zeta ^ (q n - 1) = -1) :
    s ^ a n * zeta ^ D n * phaseDTruncation n (r / s) -
      s ^ (3 * h n + 2) * zeta ^ m n * phaseMTruncation n (r / s) -
      s ^ (2 * h n + 1) * zeta ^ l n * phaseLTruncation n (r / s) -
      s * zeta ^ e n * phaseETruncation (r / s) + s ^ a n * (zeta * (1 + r / s)) =
    -zeta * r ^ (q n * (3 * h n + 2)) -
      zeta ^ h n * r ^ (q n * (2 * h n + 1)) + zeta ^ e n * r ^ q n := by
  have hsr : s + r = -r ^ q n := by linear_combination hr
  have hh : Odd (h n) := Odd.pow (by decide : Odd (3 : ℕ))
  obtain ⟨j, hj⟩ := hh
  have ho : Odd (3 * h n + 2) := ⟨3 * j + 2, by omega⟩
  have ho' : Odd (2 * h n + 1) := ⟨h n, by omega⟩
  rw [firstPhaseTruncation_identity n s r zeta hs hr hz, hsr, ho.neg_pow, ho'.neg_pow,
    ← pow_mul r (q n) (3 * h n + 2), ← pow_mul r (q n) (2 * h n + 1)]
  ring

end Ree
