/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.Parameters
public import Ree.CharThree
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! # The phase polynomial and the collapse of its derivatives

Katz's Ree phase is

    P(y) = y^a - y^(3h+2) - y^(2h+1) - y,        f_q(x) = P(x^e),

and the descended phase of Supplement D, §1 is

    Φ(w) = P(s w^e) + s^a w
         = s^a w^D - s^(3h+2) w^m - s^(2h+1) w^l - s w^e + s^a w,

with `D = ea`, `m = e(3h+2)`, `l = e(2h+1)`.

In characteristic three the exponents reduce to `D ≡ 1`, `m ≡ 2`, `l ≡ 1`,
`e ≡ 1` (mod 3), so

    Φ'(w) = s^a (w^(D-1) + 1) + s^(3h+2) w^(m-1) - s^(2h+1) w^(l-1) - s w^(e-1),

and `D-1 ≡ 0`, `m-1 ≡ 1`, `l-1 ≡ 0`, `e-1 ≡ 0`, so the second derivative
collapses to a single monomial:

    **Φ''(w) = s^(3h+2) w^(m-2).**

That collapse is what makes every nonzero critical point simple and starts the
exact-centre calculation, and it is the statement of Supplement D, §2. Both
identities are proved here, unconditionally, for `n ≥ 1`.
-/

namespace Ree

open Polynomial

variable {k : Type*} [CommRing k] [CharP k 3]

theorem three_eq_zero : (3 : k) = 0 := by
  have h := CharP.cast_eq_zero k 3
  exact_mod_cast h

/-- A natural number cast into a ring of characteristic three depends only on its
residue. -/
theorem natCast_of_mod_three {x r : ℕ} (hx : x % 3 = r) : (x : k) = (r : k) := by
  conv_lhs => rw [← Nat.div_add_mod x 3, hx]
  push_cast
  rw [three_eq_zero]
  ring

/-- **Katz's phase** `P(y) = y^a - y^(3h+2) - y^(2h+1) - y`. [Katz 2019
§3; Supplement D, §1] -/
noncomputable def phasePoly (n : ℕ) : Polynomial k :=
  X ^ a n - X ^ (3 * h n + 2) - X ^ (2 * h n + 1) - X

/-- **Katz's `f_q(x) = P(x^e)`.** -/
noncomputable def katzPoly (n : ℕ) : Polynomial k :=
  (phasePoly n).comp (X ^ e n)

/-- **The descended phase** `Φ(w) = P(s w^e) + s^a w`, expanded.
[Supplement D, §1] -/
noncomputable def descentPhase (n : ℕ) (s : k) : Polynomial k :=
  C (s ^ a n) * X ^ D n - C (s ^ (3 * h n + 2)) * X ^ m n
    - C (s ^ (2 * h n + 1)) * X ^ l n - C s * X ^ e n + C (s ^ a n) * X

/-- The expansion is the substitution: `Φ(w) = P(s w^e) + s^a w`. -/
theorem descentPhase_eq (n : ℕ) (s : k) :
    descentPhase n s = (phasePoly n).comp (C s * X ^ e n) + C (s ^ a n) * X := by
  unfold descentPhase phasePoly m l
  rw [D_eq_e_mul_a]
  simp only [sub_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← pow_mul]

section Derivative

variable {n : ℕ} (hn : 1 ≤ n) (s : k)

include hn in
/-- **The derivative of the descended phase.**  Four of the five terms survive
and the constant `s^a` joins the leading one:

    Φ' = s^a (w^(D-1) + 1) + s^(3h+2) w^(m-1) - s^(2h+1) w^(l-1) - s w^(e-1).

[Supplement D, §2] -/
theorem derivative_descentPhase :
    derivative (descentPhase n s)
      = C (s ^ a n) * (X ^ (D n - 1) + 1) + C (s ^ (3 * h n + 2)) * X ^ (m n - 1)
        - C (s ^ (2 * h n + 1)) * X ^ (l n - 1) - C s * X ^ (e n - 1) := by
  have hD : ((D n : ℕ) : k) = 1 := by
    simpa using natCast_of_mod_three (k := k) (D_mod_three n)
  have hm : ((m n : ℕ) : k) = 2 := by
    simpa using natCast_of_mod_three (k := k) (m_mod_three n)
  have hl : ((l n : ℕ) : k) = 1 := by
    simpa using natCast_of_mod_three (k := k) (l_mod_three hn)
  have he : ((e n : ℕ) : k) = 1 := by
    simpa using natCast_of_mod_three (k := k) (e_mod_three n)
  simp only [descentPhase, derivative_add, derivative_sub, derivative_C_mul,
    derivative_X_pow, derivative_X, hD, hm, hl, he, map_one, map_ofNat, mul_one]
  rw [two_eq_neg_one]
  ring

include hn in
/-- **The second derivative collapses to a single monomial**: `Φ'' =
s^(3h+2) w^(m-2)`. [Supplement D, §2] -/
theorem derivative_two_descentPhase :
    derivative (derivative (descentPhase n s))
      = C (s ^ (3 * h n + 2)) * X ^ (m n - 2) := by
  have hD : ((D n - 1 : ℕ) : k) = 0 := by
    simpa using natCast_of_mod_three (k := k) (D_sub_one_mod_three n)
  have hm : ((m n - 1 : ℕ) : k) = 1 := by
    simpa using natCast_of_mod_three (k := k) (m_sub_one_mod_three n)
  have hl : ((l n - 1 : ℕ) : k) = 0 := by
    simpa using natCast_of_mod_three (k := k) (l_sub_one_mod_three hn)
  have he : ((e n - 1 : ℕ) : k) = 0 := by
    simpa using natCast_of_mod_three (k := k) (e_sub_one_mod_three n)
  have hm2 : m n - 1 - 1 = m n - 2 := by omega
  rw [derivative_descentPhase hn s]
  simp only [derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow,
    derivative_one, add_zero, hD, hm, hl, he, map_zero, map_one, hm2, zero_mul,
    mul_zero, one_mul, sub_zero, zero_add]

end Derivative

end Ree
