/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymCompactExtremality
import ReeDefiningFieldCoefficientTrace
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! One arithmetic trace over the enlarged field suffices for the Prym
point count and all slopes: its integral value transfers to both complex
cubic characters. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Polynomial Module Ladic Ree.RationalEquationField
set_option quotPrecheck false
variable {k : Type} [Field k] [CharP k 3] [Fintype k] [DecidableEq k]
  [Algebra (ZMod 3) k] [FiniteDimensional (ZMod 3) k] (ℓ : ℕ) [Fact ℓ.Prime] (n m : ℕ)
  (t : k)
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
local notation "raw" => -definingCoefficientSum ℓ n t
local notation "T" => primeCoefficientField 3 ℓ
local notation "phase" => prymPhase n t

theorem compact_difference_of_integralTrace (z : ℤ) (trace : raw = (z : T)) :
    (Nat.card (compactPoints k ((phase).comp (X^2))) : ℂ) - Nat.card (compactPoints k phase) = -2 * (z : ℂ) := by
  let φ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 3)
  have nonzero : φ ≠ 0 := by
    intro h
    have prim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (ZMod 3)
    exact (prim (a := 1) one_ne_zero) (by change AddChar.mulShift φ 1 = 1; rw [h]; rfl)
  rw [projective_point_difference k n φ nonzero t]
  have a := complexSum_of_integralCoefficientSum ℓ n φ nonzero t z trace
  have b := complexSum_of_integralCoefficientSum ℓ n (-φ) (neg_ne_zero.mpr nonzero) t z trace
  linear_combination -a - b

theorem compact_slopes_of_singleTrace
    (trace : raw = (D n : T) * (q n : T)^(2*m*M)) {E Γ : Type*}
    [Field E] [LinearOrderedCommGroupWithZero Γ] (ι : E →+* ℂ) (v : Valuation E Γ)
    (α : Fin (2*D n) → E) (weil : ∀ i, ‖(ι (α i))^(4*M)‖ = (q n : ℝ)^(2*m*M))
    (prymTrace : (Nat.card (compactPoints k ((phase).comp (X^2))) : ℂ) -
      Nat.card (compactPoints k phase) = -∑ i, (ι (α i))^(4*M)) :
    ∀ i, (α i)^(4*M) = (q n : E)^(2*m*M) ∧ v (α i)^2 = v (q n : E)^m := by
  let z : ℤ := (D n : ℤ)*(q n : ℤ)^(2*m*M)
  have c := compact_difference_of_integralTrace ℓ n t z (by simpa [z] using trace)
  simp only [z,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at c
  have powers := prym_weil_powers ι n m M α weil (by linear_combination prymTrace - c)
  have pos : 0 < M := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  exact fun i => ⟨powers i,prym_valuation_slope_half v n m M pos (α i) (powers i)⟩

end Ree.DefiningField.PrymModel
