/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.SuzukiMatrixGroup
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

/-! **The Suzuki 2-group as a Heisenberg group.**

`P = TwoGroup n (SuzukiField n)` has centre `Z = {(0,b)}` of order `q`, and

  `[(a,b),(c,d)] = (0, a^h c + c^h a)`.

For a nontrivial character `λ` of `Z` the λ-radical `Z_λ = { x ∈ P : λ([x,y]) =
1 for all y }` controls the dimension of the simple `E[P]`-modules with central
character `λ`. This file computes it for the character attached to the absolute
trace: the radical is `{0,1}` in the `a`-coordinate, so `Z_λ` has order `2q`
and index `q/2 = h^2` in `P`.

The absolute trace `F_q -> F_2` is written as an explicit sum of Frobenius
powers rather than through `Algebra.trace`.  The only facts needed are that it
is additive, Frobenius-invariant, and equal to `1` at `1` -- the last because
`q = 2^(2n+1)` has *odd* exponent, which is the arithmetic that makes the
Suzuki groups exist at all.
-/

namespace Suzuki

open Finset

variable {n : ℕ}

/-- The absolute trace of `F_q = F_(2^(2n+1))` over `F_2`, valued in `F_q`. -/
noncomputable def absTrace (n : ℕ) (x : SuzukiField n) : SuzukiField n :=
  ∑ i ∈ Finset.range (2 * n + 1), x ^ 2 ^ i

theorem absTrace_add (x y : SuzukiField n) :
    absTrace n (x + y) = absTrace n x + absTrace n y := by
  unfold absTrace
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_pow_char_pow x y 2 i

theorem absTrace_zero : absTrace n 0 = 0 := by
  unfold absTrace
  exact Finset.sum_eq_zero fun i _ => zero_pow (Nat.two_pow_pos i).ne'

/-- The absolute trace of `1` is `1`, because `q = 2^(2n+1)` has odd exponent. -/
theorem absTrace_one : absTrace n 1 = 1 := by
  have h2 : (2 : SuzukiField n) = 0 := by
    have := CharP.cast_eq_zero (SuzukiField n) 2
    simpa using this
  unfold absTrace
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  rw [h2, zero_mul, zero_add]

theorem pow_two_pow_card (x : SuzukiField n) : x ^ 2 ^ (2 * n + 1) = x :=
  suzukiField_pow_card x

/-- The absolute trace is Frobenius-invariant. -/
theorem absTrace_sq (x : SuzukiField n) : absTrace n (x ^ 2) = absTrace n x := by
  have hstep : ∀ i, (x ^ 2 : SuzukiField n) ^ 2 ^ i = x ^ 2 ^ (i + 1) := by
    intro i
    rw [← pow_mul, pow_succ]
    ring_nf
  have hA : absTrace n (x ^ 2) = ∑ i ∈ Finset.range (2 * n + 1), x ^ 2 ^ (i + 1) := by
    unfold absTrace
    exact Finset.sum_congr rfl fun i _ => hstep i
  have e1 : ∑ i ∈ Finset.range (2 * n + 2), x ^ 2 ^ i =
      (∑ i ∈ Finset.range (2 * n + 1), x ^ 2 ^ (i + 1)) + x ^ 2 ^ 0 :=
    Finset.sum_range_succ' (fun i => x ^ 2 ^ i) (2 * n + 1)
  have e2 : ∑ i ∈ Finset.range (2 * n + 2), x ^ 2 ^ i =
      (∑ i ∈ Finset.range (2 * n + 1), x ^ 2 ^ i) + x ^ 2 ^ (2 * n + 1) :=
    Finset.sum_range_succ (fun i => x ^ 2 ^ i) (2 * n + 1)
  rw [pow_two_pow_card] at e2
  simp only [pow_zero, pow_one] at e1
  rw [hA]
  unfold absTrace
  exact add_right_cancel (e1.symm.trans e2)

theorem absTrace_pow_two_pow (x : SuzukiField n) (k : ℕ) :
    absTrace n (x ^ 2 ^ k) = absTrace n x := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hx : x ^ 2 ^ (k + 1) = (x ^ 2 ^ k) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [hx, absTrace_sq, ih]

theorem pow_h_injective (n : ℕ) :
    Function.Injective fun x : SuzukiField n => x ^ h n := by
  have hinj := (iterateFrobenius (SuzukiField n) 2 n).injective
  intro u v huv
  refine hinj ?_
  simpa [iterateFrobenius_def, h] using huv

/-- The commutator pairing of the Suzuki 2-group. -/
noncomputable def pairing (n : ℕ) (a c : SuzukiField n) : SuzukiField n :=
  a ^ h n * c + c ^ h n * a

theorem pairing_comm (a c : SuzukiField n) : pairing n a c = pairing n c a := by
  unfold pairing; ring

theorem pairing_zero_right (a : SuzukiField n) : pairing n a 0 = 0 := by
  unfold pairing
  simp [zero_pow (h_pos n).ne']

theorem pairing_self (a : SuzukiField n) : pairing n a a = 0 := by
  unfold pairing
  exact CharTwo.add_self_eq_zero _

theorem commutator_pairing (x y : TwoGroup n (SuzukiField n)) :
    x * y * x⁻¹ * y⁻¹ = TwoGroup.central (pairing n x.a y.a) :=
  TwoGroup.commutator x y

/-- **The kernel of the pairing.**  For `a ≠ 0` the only solutions of
`a^h c + c^h a = 0` are `c = 0` and `c = a`: `x = a/c` satisfies `x^h = x`,
hence `x^q = x^2`, and `x^q = x` forces `x = 1`. -/
theorem pairing_eq_zero_iff {a c : SuzukiField n} (ha : a ≠ 0) :
    pairing n a c = 0 ↔ c = 0 ∨ c = a := by
  constructor
  · intro hp
    rcases eq_or_ne c 0 with hc | hc
    · exact Or.inl hc
    refine Or.inr ?_
    have hEq : a ^ h n * c = c ^ h n * a := CharTwo.add_eq_zero.mp hp
    set x : SuzukiField n := a * c⁻¹ with hx
    have hch : (c ^ h n) ≠ 0 := pow_ne_zero _ hc
    have hxh : x ^ h n = x := by
      rw [hx, mul_pow, inv_pow]
      field_simp
      linear_combination hEq
    have h1 : x ^ (h n * h n) = x := by rw [pow_mul, hxh, hxh]
    have hq2 : q n = h n * h n * 2 := by rw [q_eq]; ring
    have hx2 : x ^ q n = x ^ 2 := by rw [hq2, pow_mul, h1]
    have hxq : x ^ q n = x := suzukiField_pow_card x
    have hxx : x * x = x * 1 := by
      rw [mul_one, ← sq, ← hx2, hxq]
    have hxne : x ≠ 0 := by
      rw [hx]; exact mul_ne_zero ha (inv_ne_zero hc)
    have hx1 : x = 1 := mul_left_cancel₀ hxne hxx
    rw [hx] at hx1
    field_simp at hx1
    exact hx1.symm
  · rintro (rfl | rfl)
    · exact pairing_zero_right a
    · exact pairing_self c

/-- The trace of the pairing, in the form used for the radical. -/
theorem absTrace_pairing (a y : SuzukiField n) :
    absTrace n (pairing n a y) = absTrace n (y * a ^ h n) + absTrace n (y * a ^ (2 * h n)) := by
  have key : absTrace n (y ^ h n * a) = absTrace n (y * a ^ (2 * h n)) := by
    have hpow : (y ^ h n * a) ^ 2 ^ (n + 1) = y * a ^ (2 * h n) := by
      rw [mul_pow, ← pow_mul, h]
      rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_two_pow_card]
      congr 1
      rw [pow_succ]
      ring
    rw [← hpow, absTrace_pow_two_pow]
  unfold pairing
  rw [absTrace_add, key]
  congr 2
  ring

/-- The absolute trace form is nondegenerate. -/
theorem eq_zero_of_absTrace_mul_eq_zero {z : SuzukiField n}
    (hz : ∀ y : SuzukiField n, absTrace n (y * z) = 0) : z = 0 := by
  by_contra hne
  have := hz z⁻¹
  rw [inv_mul_cancel₀ hne, absTrace_one] at this
  exact one_ne_zero this

/-- **The radical of the trace character.**  `a` pairs into the kernel of the
absolute trace with every element of `F_q` exactly when `a = 0` or `a = 1`.
Hence the λ-radical of the Suzuki 2-group at this character has order `2q`, of
index `q/2 = h^2` in `P`. -/
theorem absTrace_pairing_eq_zero_iff (a : SuzukiField n) :
    (∀ y : SuzukiField n, absTrace n (pairing n a y) = 0) ↔ (a = 0 ∨ a = 1) := by
  constructor
  · intro hy
    have hz : a ^ h n + a ^ (2 * h n) = 0 := by
      refine eq_zero_of_absTrace_mul_eq_zero fun y => ?_
      rw [mul_add, absTrace_add, ← absTrace_pairing]
      exact hy y
    have hsq : a ^ (2 * h n) = a ^ h n * a ^ h n := by rw [← pow_add]; congr 1; ring
    rw [hsq] at hz
    have hfac : a ^ h n * (1 + a ^ h n) = 0 := by rw [mul_add, mul_one]; exact hz
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact Or.inl (pow_eq_zero_iff (h_pos n).ne' |>.mp h1)
    · refine Or.inr ?_
      have hone : a ^ h n = 1 ^ h n := by
        rw [one_pow]
        exact (CharTwo.add_eq_zero.mp h1).symm
      exact pow_h_injective n hone
  · rintro (rfl | rfl) <;> intro y
    · rw [pairing_comm, pairing_zero_right, absTrace_zero]
    · have : pairing n 1 y = y + y ^ h n := by unfold pairing; ring
      rw [this, absTrace_add]
      have : absTrace n (y ^ h n) = absTrace n y := by
        rw [h]; exact absTrace_pow_two_pow y n
      rw [this]
      exact CharTwo.add_self_eq_zero _

end Suzuki
