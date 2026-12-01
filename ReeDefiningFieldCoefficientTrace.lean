/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeWeilNormalization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The defining-field exponential sum over the ℓ-adic coefficient field.
The same rational polynomial specializes at the two primitive cube roots
in the complex and coefficient fields. -/
noncomputable section
namespace Ree.RationalEquationField
open Ladic Polynomial Finset Ree.DefiningField
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

private theorem cubicChar_value (φ : AddChar (ZMod 3) ℂ) (a : ZMod 3) :
    φ a = φ 1 ^ a.val := by
  rw [← φ.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

private theorem complex_root_primitive (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) :
    IsPrimitiveRoot (φ 1) 3 := by
  apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 3)
  · rw [mem_nthRootsFinset (by decide : 0 < 3), ← φ.map_nsmul_eq_pow]
    rw [show (3 : ℕ) • (1 : ZMod 3) = 0 by decide, φ.map_zero_eq_one]
  · intro h
    apply hp
    ext a
    rw [cubicChar_value φ a, h, one_pow]
    rfl

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ

def definingAdditiveValue (a : ZMod 3) : T :=
  primeCoefficientCharacter 3 ℓ (Multiplicative.ofAdd (-a))

private theorem coefficientChar_value (a : ZMod 3) :
    definingAdditiveValue ℓ a = (definingCubicRoot ℓ : T)^a.val := by
  have e : (Multiplicative.ofAdd (-1 : ZMod 3))^a.val = Multiplicative.ofAdd (-a) := by
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul]
  change (primeCoefficientCharacter 3 ℓ (Multiplicative.ofAdd (-a)) : T) = _
  rw [← e, map_pow]
  rfl

private theorem coefficient_root_primitive : IsPrimitiveRoot (definingCubicRoot ℓ : T) 3 := by
  apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 3)
  · rw [mem_nthRootsFinset (by decide : 0 < 3)]
    change ((primeCoefficientCharacter 3 ℓ (Multiplicative.ofAdd (-1 : ZMod 3)))^3 : Tˣ).val = 1
    rw [← map_pow, show (Multiplicative.ofAdd (-1 : ZMod 3))^3 = 1 by decide, map_one]
    rfl
  · exact fun h => primeCoefficientCharacter_ne_one 3 ℓ
      (g := Multiplicative.ofAdd (-1 : ZMod 3)) (by decide) (Units.ext h)

private theorem cubic_transfer {A B : Type*} [Field A] [Field B] [CharZero A] [CharZero B]
    {a : A} {b : B} (ha : IsPrimitiveRoot a 3) (hb : IsPrimitiveRoot b 3)
    (P : ℚ[X]) (hz : aeval a P = 0) : aeval b P = 0 := by
  have h := minpoly.dvd ℚ a hz
  rw [← cyclotomic_eq_minpoly_rat ha (by decide), cyclotomic_eq_minpoly_rat hb (by decide)] at h
  obtain ⟨Q, rfl⟩ := h
  rw [map_mul, minpoly.aeval, zero_mul]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
  [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K] (n : ℕ)

private def phaseIndex (t x : K) : ZMod 3 :=
  Algebra.trace (ZMod 3) K ((katzPoly (k := K) n).eval x + t*x)

private def phasePolynomial (t : K) : ℚ[X] :=
  ∑ x : K, C ((quadraticChar K x : ℤ) : ℚ) * X ^ (phaseIndex n t x).val

def definingCoefficientSum (t : K) : T :=
  ∑ x : K, ((quadraticChar K x : ℤ) : T) * definingAdditiveValue ℓ (phaseIndex n t x)

private theorem complex_phase (φ : AddChar (ZMod 3) ℂ) (t : K) :
    aeval (φ 1) (phasePolynomial n t) = katzSum n (lifted φ) t := by
  simp only [phasePolynomial, map_sum, map_mul, aeval_C, aeval_X, map_pow, katzSum]
  apply sum_congr rfl
  intro x _
  change _ = ((quadraticChar K x : ℤ) : ℂ) * φ (phaseIndex n t x)
  rw [cubicChar_value φ (phaseIndex n t x)]
  simp

private theorem coefficient_phase (t : K) :
    aeval (definingCubicRoot ℓ : T) (phasePolynomial n t) = definingCoefficientSum ℓ n t := by
  simp only [phasePolynomial, map_sum, map_mul, aeval_C, aeval_X, map_pow, definingCoefficientSum,
    coefficientChar_value]
  simp

/-- Apply the integer-valued complex calculation to Katz's chosen
coefficient character, including its sign and its choice of cube root. -/
theorem definingCoefficientSum_of_normalizedTrace (φ : AddChar (ZMod 3) ℂ)
    (hp : φ ≠ 0) (t : K) (z : ℤ) (hz : normalizedTrace n φ t = (z : ℂ)) :
    -definingCoefficientSum ℓ n t = definingBeta ℓ ^ (2*n+1) * (z : T) := by
  let P : ℚ[X] := -phasePolynomial n t - (X-X^2)^(2*n+1) * C (z : ℚ)
  have bc : beta φ = φ 1 - (φ 1)^2 := by
    change φ 1 - φ (-1) = _
    rw [cubicChar_value φ (-1)]
    rfl
  have nz : beta φ ≠ 0 := by
    intro h
    have s := beta_sq φ hp
    rw [h] at s
    norm_num at s
  have h := (div_eq_iff (pow_ne_zero (2*n+1) nz)).mp hz
  have atC : aeval (φ 1) P = 0 := by
    simp only [P, map_sub, map_neg, map_mul, map_pow, aeval_X, aeval_C, complex_phase, ← bc]
    rw [map_intCast]
    linear_combination h
  have atT := cubic_transfer (complex_root_primitive φ hp) (coefficient_root_primitive ℓ) P atC
  let u : Tˣ := definingCubicRoot ℓ
  have hu : (u : T)⁻¹ = (u : T)^2 := by
    have e := (coefficient_root_primitive ℓ).pow_eq_one
    apply mul_left_cancel₀ (Units.ne_zero u)
    rw [mul_inv_cancel₀ (Units.ne_zero u)]
    change 1 = (definingCubicRoot ℓ : T) * (definingCubicRoot ℓ : T)^2
    linear_combination -e
  simp only [P, map_sub, map_neg, map_mul, map_pow, aeval_X, aeval_C, coefficient_phase] at atT
  rw [map_intCast] at atT
  change -definingCoefficientSum ℓ n t = ((u:T) - (u:T)⁻¹)^(2*n+1) * (z:T)
  rw [hu]
  exact sub_eq_zero.mp atT

/-- An integral raw trace for the chosen ℓ-adic cubic character is
the same integer for either complex primitive cubic character over
any finite extension. The two evaluations have the same cyclotomic
minimal polynomial over the rationals. -/
theorem complexSum_of_integralCoefficientSum (φ : AddChar (ZMod 3) ℂ)
    (hp : φ ≠ 0) (t : K) (z : ℤ) (hz : -definingCoefficientSum ℓ n t = (z : T)) :
    -katzSum n (lifted φ) t = (z : ℂ) := by
  let P : ℚ[X] := -phasePolynomial n t - C (z : ℚ)
  have eq : aeval (definingCubicRoot ℓ : T) P = 0 := by
    simp only [P,map_sub,map_neg,aeval_C,map_intCast,coefficient_phase,hz,sub_self]
  have h := cubic_transfer (coefficient_root_primitive ℓ) (complex_root_primitive φ hp) P eq
  simpa only [P,map_sub,map_neg,aeval_C,map_intCast,complex_phase,sub_eq_zero] using h

end Ree.RationalEquationField
