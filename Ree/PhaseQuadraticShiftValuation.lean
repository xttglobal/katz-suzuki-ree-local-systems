/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseQuadraticShiftDifference
import Mathlib.Tactic

namespace Ree
open Polynomial
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero G]

theorem phaseQuadraticShift_small (v : Valuation K G) {n : ℕ} (hn : 1 ≤ n) (s w d : K)
    (hD : v (s ^ a n * ((w + d) ^ D n - w ^ (D n - 1) * (w + d))) < 1)
    (hm : v (s ^ (3 * h n + 2) * ((w + d) ^ m n - w ^ (m n - 2) * (w + d) ^ 2)) < 1)
    (hl : v (s ^ (2 * h n + 1) * ((w + d) ^ l n - w ^ (l n - 1) * (w + d))) < 1)
    (he : v (s * ((w + d) ^ e n - w ^ (e n - 1) * (w + d))) < 1) :
    v ((descentPhase n s).eval (w + d) - (descentPhase n s).eval w -
      (descentPhase n s).derivative.eval w * d + s ^ (3 * h n + 2) * w ^ (m n - 2) * d ^ 2) < 1 := by
  rw [phaseQuadraticShift_difference hn]
  exact v.map_sub_lt (v.map_sub_lt (v.map_sub_lt hD hm) hl) he

end Ree
