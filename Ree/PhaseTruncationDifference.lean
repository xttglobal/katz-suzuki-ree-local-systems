/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseDerivative
import Ree.PhaseBinomialValuationBounds
import Mathlib.Tactic

/- The exact error decomposition for evaluation of the original phase,
proved in an abstract coefficient ring before instantiation at the field. -/
namespace Ree
set_option autoImplicit false
open Polynomial
variable {K : Type*} [CommRing K] [CharP K 3]

theorem phaseTruncation_difference (n : ℕ) (s zeta t : K) :
    (descentPhase n s).eval (zeta * (1 + t)) -
    (s ^ a n * zeta ^ D n * phaseDTruncation n t -
      s ^ (3 * h n + 2) * zeta ^ m n * phaseMTruncation n t -
      s ^ (2 * h n + 1) * zeta ^ l n * phaseLTruncation n t -
      s * zeta ^ e n * phaseETruncation t + s ^ a n * (zeta * (1 + t))) =
    zeta ^ D n * (s ^ a n * ((1 + t) ^ D n - phaseDTruncation n t)) -
      zeta ^ m n * (s ^ (3 * h n + 2) * ((1 + t) ^ m n - phaseMTruncation n t)) -
      zeta ^ l n * (s ^ (2 * h n + 1) * ((1 + t) ^ l n - phaseLTruncation n t)) -
      zeta ^ e n * (s * ((1 + t) ^ e n - phaseETruncation t)) := by
  simp only [descentPhase, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, mul_pow]
  ring

end Ree
