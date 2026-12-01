/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseDerivative

namespace Ree
open Polynomial
variable {K L : Type*} [Field K] [Field L]

theorem descentPhase_map (φ : K →+* L) (n : ℕ) (s : K) :
    (descentPhase n s).map φ = descentPhase n (φ s) := by
  simp only [descentPhase, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, φ.map_pow]

theorem descentPhase_eval_map (φ : K →+* L) (n : ℕ) (s w : K) :
    φ ((descentPhase n s).eval w) = (descentPhase n (φ s)).eval (φ w) := by
  rw [← eval_map_apply, descentPhase_map]

end Ree
