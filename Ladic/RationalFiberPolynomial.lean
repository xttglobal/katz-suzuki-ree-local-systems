/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalWronskian
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! The fiber polynomial of P/Q at a regular source coordinate. Its
root multiplicity is the local fiber multiplicity. Differentiating its
local factorization gives the tame differential exponent e-1. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

def rationalFiberPolynomial (P Q : K[X]) (c : K) : K[X] :=
  P - C (P.eval c / Q.eval c) * Q

theorem rationalFiberPolynomial_eval (P Q : K[X]) (c : K) (hq : Q.eval c ≠ 0) :
    (rationalFiberPolynomial P Q c).eval c = 0 := by
  simp only [rationalFiberPolynomial, eval_sub, eval_mul, eval_C]
  rw [div_mul_cancel₀ _ hq, sub_self]

theorem rationalFiberPolynomial_wronskian (P Q : K[X]) (c : K) :
    wronskian Q (rationalFiberPolynomial P Q c) = wronskian Q P := by
  simp only [rationalFiberPolynomial, wronskian, derivative_sub, derivative_mul,
    derivative_C, zero_mul, zero_add]
  ring

theorem rationalFiberPolynomial_ne_zero (P Q : K[X]) (c : K) (hw : wronskian Q P ≠ 0) :
    rationalFiberPolynomial P Q c ≠ 0 := by
  intro hz
  apply hw
  rw [← rationalFiberPolynomial_wronskian P Q c, hz]
  simp [wronskian]

theorem wronskian_parameter_pow (Q H : K[X]) (c : K) (e : ℕ) :
    wronskian Q ((X - C c)^(e+1) * H) =
      (X - C c)^e * (C ((e+1 : ℕ) : K) * Q * H + (X - C c) * wronskian Q H) := by
  simp only [wronskian]
  rw [derivative_mul, derivative_X_sub_C_pow]
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

theorem wronskian_rootMultiplicity_tame (Q U : K[X]) (c : K)
    (hq : Q.eval c ≠ 0) (hu : U ≠ 0) (hc : U.eval c = 0)
    (he : (U.rootMultiplicity c : K) ≠ 0) :
    (wronskian Q U).rootMultiplicity c = U.rootMultiplicity c - 1 := by
  obtain ⟨H, hU, hH⟩ := U.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hu c
  have hHc : H.eval c ≠ 0 := by simpa only [dvd_iff_isRoot, IsRoot] using hH
  have hm : U.rootMultiplicity c - 1 + 1 = U.rootMultiplicity c :=
    Nat.sub_add_cancel ((rootMultiplicity_pos hu).mpr hc)
  let G := C (U.rootMultiplicity c : K) * Q * H + (X - C c) * wronskian Q H
  have hG : G.eval c ≠ 0 := by
    simpa only [G, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self,
      zero_mul, add_zero] using mul_ne_zero (mul_ne_zero he hq) hHc
  have hG0 : G ≠ 0 := fun hz => hG (by rw [hz, eval_zero])
  have hW : wronskian Q U = G * (X - C c)^(U.rootMultiplicity c - 1) := by
    conv_lhs => rw [hU, ← hm, wronskian_parameter_pow]
    rw [hm, mul_comm]
  rw [hW, rootMultiplicity_mul_X_sub_C_pow hG0, rootMultiplicity_eq_zero hG, zero_add]

theorem rationalFiberPolynomial_tame_order (P Q : K[X]) (c : K)
    (hq : Q.eval c ≠ 0) (hw : wronskian Q P ≠ 0)
    (he : ((rationalFiberPolynomial P Q c).rootMultiplicity c : K) ≠ 0) :
    (wronskian Q P).rootMultiplicity c = (rationalFiberPolynomial P Q c).rootMultiplicity c - 1 := by
  rw [← rationalFiberPolynomial_wronskian P Q c]
  exact wronskian_rootMultiplicity_tame Q _ c hq (rationalFiberPolynomial_ne_zero P Q c hw)
    (rationalFiberPolynomial_eval P Q c hq) he

end Ladic
