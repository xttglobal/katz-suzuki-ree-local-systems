/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittChartAlgebra

/-! Naturality of the full polynomial Witt chart and its coefficient
errors under the field inclusion.
-/

namespace Suzuki

open Polynomial

variable {K L : Type*} [Field K] [Field L]

theorem map_wittChartPhase (f : K →+* L) (n : ℕ) (s a : K) :
    W₂.map (Polynomial.mapRingHom f) (wittChartPhase n s a) = wittChartPhase n (f s) (f a) := by
  simp [wittChartPhase, wittChartInput, map_Q]

theorem map_wittPolynomial_constant (f : K →+* L) (w : W₂ K) :
    W₂.map (Polynomial.mapRingHom f) (W₂.map C w) = W₂.map C (W₂.map f w) := by
  rw [W₂.eq_pair w]
  simp only [W₂.map_pair, Polynomial.coe_mapRingHom, map_C]

theorem map_wittPolynomial_coeff (f : K →+* L) (w : W₂ K[X]) (i : Fin 2) (j : ℕ) :
    ((W₂.map (Polynomial.mapRingHom f) w).coeff i).coeff j = f ((w.coeff i).coeff j) := by
  rw [W₂.eq_pair w]
  fin_cases i <;> simp [W₂.map_pair]

end Suzuki
