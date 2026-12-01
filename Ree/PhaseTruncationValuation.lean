/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseTruncationDifference
import Mathlib.Tactic

/- Assemble the four phase error bounds before instantiating the large
original tower field. The modules that use these bounds prove them. -/
namespace Ree
set_option autoImplicit false
open Polynomial
variable {K G : Type*} [CommRing K] [CharP K 3]
  [LinearOrderedCommMonoidWithZero G]

theorem phaseTruncation_valuation_bound (v : Valuation K G) (n : ℕ) (s zeta t : K)
    (hz : v zeta = 1)
    (hD : v (s ^ a n * ((1 + t) ^ D n - phaseDTruncation n t)) < 1)
    (hm : v (s ^ (3 * h n + 2) * ((1 + t) ^ m n - phaseMTruncation n t)) < 1)
    (hl : v (s ^ (2 * h n + 1) * ((1 + t) ^ l n - phaseLTruncation n t)) < 1)
    (he : v (s * ((1 + t) ^ e n - phaseETruncation t)) < 1) :
    v ((descentPhase n s).eval (zeta * (1 + t)) -
    (s ^ a n * zeta ^ D n * phaseDTruncation n t -
      s ^ (3 * h n + 2) * zeta ^ m n * phaseMTruncation n t -
      s ^ (2 * h n + 1) * zeta ^ l n * phaseLTruncation n t -
      s * zeta ^ e n * phaseETruncation t + s ^ a n * (zeta * (1 + t)))) < 1 := by
  have hu (d : ℕ) (x : K) : v (zeta ^ d * x) = v x := by
    rw [map_mul, map_pow, hz, one_pow, one_mul]
  rw [phaseTruncation_difference]
  apply v.map_sub_lt
  · apply v.map_sub_lt
    · apply v.map_sub_lt
      · rwa [hu]
      · rwa [hu]
    · rwa [hu]
  · rwa [hu]

end Ree
