/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalInvolutionSeparation
public import Ladic.ValuationDistinctValues
public import Mathlib.Order.Fin.Basic

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange

/-- Exponents after raising every row value to q². -/
def rowValueExponents (n : ℕ) : Fin 7 → ℕ :=
  ![0, q n ^ 2, q n ^ 2 + 3 * h n * q n,
    q n ^ 2 + 3 * h n * q n + q n,
    q n ^ 2 + 3 * h n * q n + 2 * q n,
    q n ^ 2 + 3 * h n * q n + 2 * q n + 3 * h n,
    q n ^ 2 + 3 * h n * q n + 2 * q n + 3 * h n + 1]

theorem rowValueExponents_strictMono (n : ℕ) : StrictMono (rowValueExponents n) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  have hq := q_pos n
  have hh := h_pos n
  have hq2 : 0 < q n ^ 2 := pow_pos hq _
  have hp : 0 < 3 * h n * q n := Nat.mul_pos (Nat.mul_pos (by decide) hh) hq
  intro i
  fin_cases i <;> dsimp [rowValueExponents] <;> omega

theorem row_valuation_power (n : ℕ) (i : Fin 7) :
    valuation n (involutionRow n (coordinates n) i) ^ (q n ^ 2) =
      valuation n (coordinates n).R ^ rowValueExponents n i := by
  have hc : (embeddedField n).val.toRingHom (involutionRow n (coordinates n) i) =
      involutionRow n (LaurentTower.coordinates n) i :=
    (congrFun (map_involutionRow (embeddedField n).val.toRingHom n (coordinates n)) i).symm
  change LaurentTower.valuation n ((embeddedField n).val.toRingHom
    (involutionRow n (coordinates n) i)) ^
    (q n ^ 2) = LaurentTower.valuation n (LaurentTower.coordinates n).R ^ rowValueExponents n i
  rw [hc]
  fin_cases i
  · simp [involutionRow, rowValueExponents]
  · simp [involutionRow, rowValueExponents]
  · change LaurentTower.valuation n (LaurentTower.auxiliary₁ n) ^ (q n ^ 2) =
      LaurentTower.valuation n (LaurentTower.coordinates n).R ^ (q n ^ 2 + 3 * h n * q n)
    rw [pow_two, pow_mul, (LaurentTower.auxiliary₁_value n).2, ← pow_mul]
    congr 1
    ring
  · change LaurentTower.valuation n (-LaurentTower.auxiliary₂ n) ^ (q n ^ 2) =
      LaurentTower.valuation n (LaurentTower.coordinates n).R ^ (q n ^ 2 + 3 * h n * q n + q n)
    rw [Valuation.map_neg, pow_two, pow_mul, (LaurentTower.auxiliary₂_value n).2, ← pow_mul]
    congr 1
    ring
  · change LaurentTower.valuation n (-LaurentTower.auxiliary₃ n) ^ (q n ^ 2) =
      LaurentTower.valuation n (LaurentTower.coordinates n).R ^ (q n ^ 2 + 3 * h n * q n + 2 * q n)
    rw [Valuation.map_neg, pow_two, pow_mul, (LaurentTower.auxiliary₃_value n).2, ← pow_mul]
    congr 1
    ring
  · exact (LaurentTower.auxiliary₆_value n).2
  · change LaurentTower.valuation n (-LaurentTower.auxiliary₈ n) ^ (q n ^ 2) = _
    rw [Valuation.map_neg]
    exact (LaurentTower.auxiliary₈_value n).2

theorem row_values_injective (n : ℕ) :
    Function.Injective (fun i => valuation n (involutionRow n (coordinates n) i)) := by
  intro i j he
  have hp := congrArg (fun x => x ^ (q n ^ 2)) he
  rw [row_valuation_power, row_valuation_power] at hp
  apply (rowValueExponents_strictMono n).injective
  exact (pow_right_strictMono₀ (LaurentTower.R_value n).1).injective hp

theorem involutionRow_linearIndependent (n : ℕ) :
    LinearIndependent (LaurentTower.Constants n) (involutionRow n (coordinates n)) := by
  apply Ladic.valuation_distinct_values_linearIndependent (valuation n)
    (involutionRow n (coordinates n)) _ (row_values_injective n)
  intro i he
  have hp := row_valuation_power n i
  rw [he, map_zero, zero_pow (pow_ne_zero _ (q_pos n).ne')] at hp
  exact (ne_of_gt (pow_pos (zero_lt_one.trans (LaurentTower.R_value n).1)
    (rowValueExponents n i))) hp.symm

end Ree.RationalEquationField
