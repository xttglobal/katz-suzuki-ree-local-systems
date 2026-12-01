/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentExactCriticalCenterValues
import Mathlib.Algebra.Polynomial.FieldDivision

/- Each constructed critical centre is simple in the source derivative
polynomial, already over its degree-q field. -/
namespace Ree.LaurentTower
open Polynomial
set_option autoImplicit false

theorem originalExactCriticalCenter_secondDerivative_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    (descentPhase n (originalFirstClusterS n)).derivative.derivative.eval
      (originalExactCriticalCenter hn eta a) ≠ 0 := by
  rw [derivative_two_descentPhase hn]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  apply mul_ne_zero (pow_ne_zero _ (originalFirstClusterS_ne_zero n))
  apply pow_ne_zero
  intro he
  have hv := originalExactCriticalCenter_value hn eta a
  rw [he, map_zero] at hv
  exact zero_ne_one hv

theorem originalExactCriticalCenter_rootMultiplicity {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    (descentPhase n (originalFirstClusterS n)).derivative.rootMultiplicity
      (originalExactCriticalCenter hn eta a) = 1 := by
  let P := (descentPhase n (originalFirstClusterS n)).derivative
  let c := originalExactCriticalCenter hn eta a
  have hder : P.derivative.eval c ≠ 0 :=
    originalExactCriticalCenter_secondDerivative_ne_zero hn eta a
  have hP : P ≠ 0 := by
    intro he
    simp only [he, derivative_zero, eval_zero] at hder
    exact hder rfl
  have hroot : P.IsRoot c := originalExactCriticalCenter_isRoot hn eta a
  have hpos : 0 < P.rootMultiplicity c := (rootMultiplicity_pos hP).mpr hroot
  have hupper : ¬ 1 < P.rootMultiplicity c := by
    intro he
    exact hder ((one_lt_rootMultiplicity_iff_isRoot hP).mp he).2
  change P.rootMultiplicity c = 1
  exact le_antisymm (le_of_not_gt hupper) (Nat.succ_le_of_lt hpos)

end Ree.LaurentTower
