/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.WildGroup
import Ree.PhaseDerivative
import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The Katz sum at the third marked point of Gross's quotient. The sum
identity uses the Ree field, field trace, quadratic character, and Katz
polynomial. Hasse–Davenport supplies the numerical Gauss factor (see
Supplement E). -/

namespace Ree.GrossMarkedPoint
open Polynomial

private theorem ell_decomposition (n : ℕ) :
    l n = (2 * h n - 1) * (q n - 1) + h n := by
  have he := e_add n
  have hq := q_eq n
  have hh := h_pos n
  have hqpos := q_pos n
  unfold l
  zify [show 1 ≤ 2 * h n by omega, hqpos] at *
  nlinarith [he, hq, congrArg (fun x : ℤ => x * (2 * (h n : ℤ) + 1)) he]

private theorem unit_period (n : ℕ) (x : (ReeField n)ˣ) : x ^ (q n - 1) = 1 := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  have hc : Nat.card (ReeField n)ˣ = q n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Fintype.card_eq_nat_card, reeField_card]
  rw [← hc]
  exact pow_card_eq_one'

private theorem period_power (n k r : ℕ) (x : (ReeField n)ˣ) :
    x ^ (k * (q n - 1) + r) = x ^ r := by
  rw [pow_add, Nat.mul_comm k, pow_mul, unit_period, one_pow, one_mul]

theorem phase_on_units (n : ℕ) (x : (ReeField n)ˣ) :
    (katzPoly n).eval (x : ReeField n) = -(x : ReeField n) ^ h n - (x : ReeField n) ^ e n := by
  have hd : x ^ D n = x := by rw [D_sub_one, period_power, pow_one]
  have hm : x ^ m n = x := by rw [m_sub_one, period_power, pow_one]
  have hl : x ^ l n = x ^ h n := by rw [ell_decomposition, period_power]
  simp only [katzPoly, phasePoly, eval_comp, eval_sub, eval_pow, eval_X, ← pow_mul,
    ← D_eq_e_mul_a]
  change (x : ReeField n) ^ D n - (x : ReeField n) ^ m n -
    (x : ReeField n) ^ l n - (x : ReeField n) ^ e n = _
  rw [show (x : ReeField n) ^ D n = x by exact_mod_cast hd,
    show (x : ReeField n) ^ m n = x by exact_mod_cast hm,
    show (x : ReeField n) ^ l n = (x : ReeField n) ^ h n by exact_mod_cast hl]
  ring

private noncomputable def powerEquiv (n : ℕ) : (ReeField n)ˣ ≃ (ReeField n)ˣ where
  toFun x := x ^ e n
  invFun x := x ^ a n
  left_inv x := by change (x ^ e n) ^ a n = x; rw [← pow_mul, e_mul_a_sub, period_power, pow_one]
  right_inv x := by
    change (x ^ a n) ^ e n = x
    rw [← pow_mul, Nat.mul_comm (a n) (e n), e_mul_a_sub, period_power, pow_one]

private theorem trace_pow_three (n : ℕ) (x : ReeField n) :
    Algebra.trace (ZMod 3) _ (x ^ 3) = Algebra.trace (ZMod 3) _ x := by
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (ReeField n)) x
  simpa only [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ZMod.card] using h

private theorem trace_pow_h (n : ℕ) (x : ReeField n) :
    Algebra.trace (ZMod 3) _ (x ^ h n) = Algebra.trace (ZMod 3) _ x := by
  have aux (i : ℕ) : Algebra.trace (ZMod 3) _ (x ^ 3 ^ i) = Algebra.trace (ZMod 3) _ x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, trace_pow_three, ih]
  exact aux n

noncomputable section
open scoped Classical
local instance (n : ℕ) : Fintype (ReeField n) := Fintype.ofFinite _

/-- The unnormalized sum at t = 1 is the quadratic Gauss sum for the
negative additive character. This holds for every function of the trace. -/
theorem sum_at_one (n : ℕ) (ψ : ZMod 3 → ℂ) :
    (∑ x : (ReeField n)ˣ, (quadraticChar (ReeField n) (x : ReeField n) : ℂ) *
      ψ (Algebra.trace (ZMod 3) _ ((katzPoly n).eval (x : ReeField n) + x))) =
    ∑ y : (ReeField n)ˣ, (quadraticChar (ReeField n) (y : ReeField n) : ℂ) *
      ψ (Algebra.trace (ZMod 3) _ (-(y : ReeField n))) := by
  apply Fintype.sum_equiv (powerEquiv n)
  intro x
  have he : Odd (e n) := by
    have eqn := e_add n
    have ⟨u, hu⟩ := odd_q n
    have ⟨v, hv⟩ := odd_h n
    exact ⟨(e n - 1) / 2, by omega⟩
  change _ = (quadraticChar (ReeField n) ((x : ReeField n) ^ e n) : ℂ) * _
  rw [map_pow, phase_on_units, map_add, map_sub, map_neg, trace_pow_h]
  rcases quadraticChar_dichotomy x.ne_zero with hx | hx
  · simp [powerEquiv, hx]; congr 1; abel
  · simp [powerEquiv, hx, he.neg_one_pow]; congr 1; abel

/-- Every rational character value of an element of order seven is its degree
modulo seven. In the Ree degrees the two possible residues exclude both signs. -/
theorem degree_residues (n : ℕ) : (D n : ZMod 7) = 0 ∨ (D n : ZMod 7) = 3 := by
  have residues (i : ℕ) : (q i : ZMod 7) = 3 ∨ (q i : ZMod 7) = 6 ∨ (q i : ZMod 7) = 5 := by
    induction i with
    | zero => decide
    | succ i ih =>
      have hnext : q (i+1) = q i * 9 := by
        unfold q
        rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
        rfl
      rw [hnext, Nat.cast_mul]
      rcases ih with h | h | h <;> rw [h] <;> decide
  have hd := congrArg (Nat.cast : ℕ → ZMod 7) (D_add n)
  push_cast at hd
  rcases residues n with h | h | h <;> rw [h] at hd
  · left; linear_combination (norm := (ring_nf; decide)) hd
  · right; linear_combination (norm := (ring_nf; decide)) hd
  · left; linear_combination (norm := (ring_nf; decide)) hd

/-- For the multiplicity polynomial of the eigenvalues of an element of order
seven, the product below is the trace times its complex conjugate. -/
theorem order_seven_trace_product_ne_one (n : ℕ) (P : ℤ[X])
    (hd : P.eval 1 = D n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    aeval ζ P * aeval (ζ ^ 6) P ≠ 1 := by
  intro H
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let A := P * P.comp (X ^ 6) - 1
  have hz : aeval ζ A = 0 := by
    simp only [A, map_sub, map_mul, aeval_comp, aeval_X_pow, map_one, H, sub_self]
  have hdvd : cyclotomic 7 ℤ ∣ A := by
    rw [cyclotomic_eq_minpoly hζ (by decide)]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral (by decide)) hz
  obtain ⟨Q, hQ⟩ := hdvd
  have hv := congrArg (Polynomial.eval 1) hQ
  simp only [A, eval_sub, eval_mul, eval_comp, eval_pow, eval_X, one_pow,
    eval_one, eval_one_cyclotomic_prime, hd] at hv
  have hm := congrArg (Int.cast : ℤ → ZMod 7) hv
  push_cast at hm
  rw [show (7 : ZMod 7) = 0 by decide, zero_mul] at hm
  rcases degree_residues n with h | h <;> rw [h] at hm <;> revert hm <;> decide

end
end Ree.GrossMarkedPoint
