/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.LaurentComplete
import Ree.LaurentResidue
import Ladic.ValuedLang
import Ladic.AlgClosedCubicASRoot
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.LinearCombination

/- Every integral error in the original completed Laurent field is a
cubic AS coboundary in that same field. Residue approximation, geometric
constants and Henselian positive Lang lifting are discharged on the
field. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance actualValuationHenselian (n : ℕ) :
    HenselianLocalRing (valuation n).valuationSubring := by
  rw [valuation_valuationSubring_eq]
  infer_instance

theorem originalLaurentIntegralASRoot (n : ℕ) (b : Extension n)
    (hb : valuation n b ≤ 1) :
    ∃ z : Extension n, z ^ 3 - z = b ∧ valuation n z ≤ 1 := by
  obtain ⟨a, ha⟩ := valuation_residue_exists n b hb
  obtain ⟨c, hc⟩ := Ladic.algClosedCubicASRoot a
  have ht : geometricConstants n c ^ 3 - geometricConstants n c = geometricConstants n a := by
    rw [← map_pow, ← map_sub, hc]
  obtain ⟨x, hx, hxv, _⟩ := Ladic.valued_lang_exists (valuation n) 3 (by decide)
    (b - geometricConstants n a) ha
  refine ⟨geometricConstants n c + x, ?_,
    (valuation n).map_add_le (geometricConstants_integral n c) hxv.le⟩
  rw [add_pow_char]
  linear_combination ht + hx

end Ree.LaurentTower
