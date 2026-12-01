/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstCoordinateComplete
import Ree.LaurentResidue
import Ladic.ValuedLang
import Ladic.AlgClosedCubicASRoot
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.LinearCombination

/- Every integral error is an AS coboundary already in the degree-q
first-coordinate field; the q³ scalar tower is not required. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def firstCoordinateConstants (n : ℕ) : Constants n →+* firstField n :=
  (algebraMap (Base n) (firstField n)).comp HahnSeries.C

theorem firstCoordinateConstants_integral (n : ℕ) (a : Constants n) :
    firstCoordinateValuation n (firstCoordinateConstants n a) ≤ 1 :=
  geometricConstants_integral n a

theorem firstCoordinate_residue_exists (n : ℕ) (b : firstField n)
    (hb : firstCoordinateValuation n b ≤ 1) :
    ∃ a : Constants n, firstCoordinateValuation n (b - firstCoordinateConstants n a) < 1 :=
  valuation_residue_exists n (b : Extension n) hb

theorem originalFirstCoordinateIntegralASRoot (n : ℕ) (b : firstField n)
    (hb : firstCoordinateValuation n b ≤ 1) :
    ∃ z : firstField n, z ^ 3 - z = b ∧ firstCoordinateValuation n z ≤ 1 := by
  obtain ⟨a, ha⟩ := firstCoordinate_residue_exists n b hb
  obtain ⟨c, hc⟩ := Ladic.algClosedCubicASRoot a
  have ht : firstCoordinateConstants n c ^ 3 - firstCoordinateConstants n c =
      firstCoordinateConstants n a := by
    rw [← map_pow, ← map_sub, hc]
  obtain ⟨x, hx, hxv, _⟩ := Ladic.valued_lang_exists (firstCoordinateValuation n) 3
    (by decide) (b - firstCoordinateConstants n a) ha
  refine ⟨firstCoordinateConstants n c + x, ?_,
    (firstCoordinateValuation n).map_add_le (firstCoordinateConstants_integral n c) hxv.le⟩
  rw [add_pow_char]
  linear_combination ht + hx

end Ree.LaurentTower
