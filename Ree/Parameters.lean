/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Cases

@[expose] public section

/-! # Arithmetic parameters of the Ree family

`h = 3^n`, `q = 3h^2 = 3^(2n+1)`, `e = q - 3h + 1`, `a = q + 3h + 1`,
`D = q^2 - q + 1 = ea`, `m = e(3h+2)`, `l = e(2h+1)`.

All definitions use natural numbers; the lemmas below discharge the truncation
issues in `e`, `D`, `m - 1`, `l - 1`.

Source: the paper, §1, and Supplement D, §1.
-/

namespace Ree

/-- `h = 3^n`. -/
def h (n : ℕ) : ℕ := 3 ^ n
/-- `q = 3^(2n+1)`. -/
def q (n : ℕ) : ℕ := 3 ^ (2 * n + 1)
/-- `e = q - 3h + 1`, the degree of the Kummer descent. -/
def e (n : ℕ) : ℕ := q n + 1 - 3 * h n
/-- `a = q + 3h + 1`. -/
def a (n : ℕ) : ℕ := q n + 3 * h n + 1
/-- `D = q^2 - q + 1`, the rank of the Ree representation. -/
def D (n : ℕ) : ℕ := q n ^ 2 + 1 - q n
/-- `m = e(3h+2)`, the second exponent of the phase. -/
def m (n : ℕ) : ℕ := e n * (3 * h n + 2)
/-- `l = e(2h+1)`, the third exponent of the phase. -/
def l (n : ℕ) : ℕ := e n * (2 * h n + 1)

theorem h_pos (n : ℕ) : 0 < h n := pow_pos (by decide) _

theorem h_ge_three {n : ℕ} (hn : 1 ≤ n) : 3 ≤ h n :=
  le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hn)

/-- `q = 3h^2`. -/
theorem q_eq (n : ℕ) : q n = 3 * h n ^ 2 := by
  unfold q h
  rw [show 2 * n + 1 = 1 + n * 2 by omega, pow_add, pow_mul]
  ring

theorem q_pos (n : ℕ) : 0 < q n := pow_pos (by decide) _

theorem q_gt_one (n : ℕ) : 1 < q n := Nat.one_lt_pow (by omega) (by decide)

theorem q_ge_twentyseven {n : ℕ} (hn : 1 ≤ n) : 27 ≤ q n := by
  rw [q_eq]
  have := h_ge_three hn
  nlinarith

/-- `3h < q` for `n ≥ 1`: the truncation in `e` is harmless. -/
theorem three_h_lt_q {n : ℕ} (hn : 1 ≤ n) : 3 * h n < q n := by
  rw [q_eq]
  have := h_ge_three hn
  nlinarith

theorem three_h_le_q (n : ℕ) : 3 * h n ≤ q n := by
  rw [q_eq]
  have := h_pos n
  nlinarith

/-- The untruncated form of `e`. -/
theorem e_add (n : ℕ) : e n + 3 * h n = q n + 1 := by
  have := three_h_le_q n
  unfold e
  omega

theorem e_pos (n : ℕ) : 0 < e n := by
  have := e_add n; have := h_pos n; have := three_h_le_q n; omega

theorem e_lt_q (n : ℕ) : e n < q n := by
  have := e_add n; have := h_pos n; omega

/-- The untruncated form of `D`. -/
theorem D_add (n : ℕ) : D n + q n = q n ^ 2 + 1 := by
  have : q n ≤ q n ^ 2 := by nlinarith [q_pos n]
  unfold D
  omega

/-- `D - 1 = q(q-1)`: the degree of the derivative of the phase, and the number
of exact critical centres — `q` of them in each of `q - 1` residue clusters.
[Supplement D, §2] -/
theorem D_sub_one (n : ℕ) : D n = q n * (q n - 1) + 1 := by
  have h1 := D_add n
  have h2 : q n * (q n - 1) = q n ^ 2 - q n := by
    cases' Nat.exists_eq_add_of_le (q_pos n) with k hk
    rw [Nat.mul_sub, ← pow_two, mul_one]
  have : q n ≤ q n ^ 2 := by nlinarith [q_pos n]
  omega

/-- **`D = ea`.** [Theorem 1 of the paper] -/
theorem D_eq_e_mul_a (n : ℕ) : D n = e n * a n := by
  have he := e_add n
  have hD := D_add n
  have h9 : 9 * h n ^ 2 = 3 * q n := by rw [q_eq]; ring
  unfold a
  nlinarith [h_pos n, q_pos n]

/-- `ea - (D - 1) = 1`, the identity used to normalize the integrand. -/
theorem e_mul_a_sub (n : ℕ) : e n * a n = q n * (q n - 1) + 1 := by
  rw [← D_eq_e_mul_a, D_sub_one]

/-- `m - 1 = (3h-1)(q-1)`. [Supplement D, §1] -/
theorem m_sub_one (n : ℕ) : m n = (3 * h n - 1) * (q n - 1) + 1 := by
  have he := e_add n
  have h9 : 9 * h n ^ 2 = 3 * q n := by rw [q_eq]; ring
  have hh := h_pos n
  have hq := q_pos n
  have h1 : 3 * h n - 1 + 1 = 3 * h n := by omega
  have h2 : q n - 1 + 1 = q n := by omega
  unfold m
  zify [show 1 ≤ 3 * h n by omega, show 1 ≤ q n by omega]
  nlinarith [he, h9]

/-- `l - 1 = h(2q - 3h - 1)`. [Supplement D, §1] -/
theorem l_sub_one (n : ℕ) : l n = h n * (2 * q n - 3 * h n - 1) + 1 := by
  have hh := h_pos n
  have he := e_add n
  have hq3 := q_eq n
  have hle : 3 * h n + 1 ≤ 2 * q n := by have := three_h_le_q n; omega
  obtain ⟨X, hX⟩ := Nat.exists_eq_add_of_le hle
  have hXeq : 2 * q n - 3 * h n - 1 = X := by omega
  unfold l
  rw [hXeq]
  have he' : (e n : ℤ) + 3 * (h n : ℤ) = (q n : ℤ) + 1 := by exact_mod_cast he
  have hq3' : (q n : ℤ) = 3 * (h n : ℤ) ^ 2 := by exact_mod_cast hq3
  have hX' : 2 * (q n : ℤ) = 3 * (h n : ℤ) + 1 + (X : ℤ) := by exact_mod_cast hX
  have key : (e n : ℤ) * (2 * (h n : ℤ) + 1) = (h n : ℤ) * (X : ℤ) + 1 := by
    linear_combination (2 * (h n : ℤ) + 1) * he' + (h n : ℤ) * hX' + hq3'
  exact_mod_cast key

/-- `l = h + (q-1)(2h-1)`: the form of `l` that the cluster exponent
`ζ^(l-1) = -ζ^(h-1)` is read off from. [Supplement D, §1] -/
theorem l_eq_h_add (n : ℕ) : l n = h n + (q n - 1) * (2 * h n - 1) := by
  have hh := h_pos n
  have he := e_add n
  have hq3 := q_eq n
  have hq1 : 1 ≤ q n := q_pos n
  have he' : (e n : ℤ) + 3 * (h n : ℤ) = (q n : ℤ) + 1 := by exact_mod_cast he
  have hq3' : (q n : ℤ) = 3 * (h n : ℤ) ^ 2 := by exact_mod_cast hq3
  unfold l
  zify [hq1, show 1 ≤ 2 * h n by omega]
  linear_combination (2 * (h n : ℤ) + 1) * he' + 2 * hq3'

theorem odd_q (n : ℕ) : Odd (q n) := by
  unfold q
  exact Odd.pow (by decide)

theorem even_three_h_sub_one (n : ℕ) : Even (3 * h n - 1) := by
  have : Odd (3 * h n) := by
    have : (3 : ℕ) * h n = 3 ^ (n + 1) := by unfold h; ring
    rw [this]
    exact Odd.pow (by decide)
  obtain ⟨j, hj⟩ := this
  refine ⟨j, ?_⟩
  omega

theorem odd_two_h_sub_one (n : ℕ) : Odd (2 * h n - 1) := by
  have := h_pos n
  refine ⟨h n - 1, ?_⟩
  omega

/-- `e ≡ 1 (mod 3h)`: `e = 3h(h-1) + 1`. [Supplement D, §1] -/
theorem e_eq_three_h_mul (n : ℕ) : e n = 3 * h n * (h n - 1) + 1 := by
  have he := e_add n
  have hq := q_eq n
  have hh := h_pos n
  have h1 : h n - 1 + 1 = h n := by omega
  zify [show 1 ≤ h n by omega]
  nlinarith [he, hq]

/-- `q^3 + 1 = (q+1) D`: the Ree group order factors through the rank. -/
theorem q_cube_add_one (n : ℕ) : q n ^ 3 + 1 = (q n + 1) * D n := by
  have hD := D_add n
  have : q n ≤ q n ^ 2 := by nlinarith [q_pos n]
  nlinarith [hD]

/-- `genus(C) = 2D - 1 = 2q(q-1) + 1`. [The paper, §1] -/
theorem two_D_sub_one (n : ℕ) : 2 * D n - 1 = 2 * (q n * (q n - 1)) + 1 := by
  rw [D_sub_one]; omega

/-- **`gcd(2h+1, q-1) = 1`.** This is what makes tame scaling act freely and
transitively on the nonzero central characters (§5 of the proof). The proof:
`4(3h^2-1) ≡ -1 (mod 2h+1)`, in the explicit form `(2h+1) · 3(2h-1) = 4(q-1) +
1`. [The paper, §1] -/
theorem coprime_two_h_add_one (n : ℕ) : Nat.Coprime (2 * h n + 1) (q n - 1) := by
  have hh := h_pos n
  have hq1 : 1 ≤ q n := q_pos n
  have hq3 := q_eq n
  have key : (2 * h n + 1) * (3 * (2 * h n - 1)) = 4 * (q n - 1) + 1 := by
    have h1 : 1 ≤ 2 * h n := by omega
    have hq3' : (q n : ℤ) = 3 * (h n : ℤ) ^ 2 := by exact_mod_cast hq3
    zify [h1, hq1]
    rw [hq3']
    ring
  set d := Nat.gcd (2 * h n + 1) (q n - 1) with hd
  have d1 : d ∣ 2 * h n + 1 := Nat.gcd_dvd_left _ _
  have d2 : d ∣ q n - 1 := Nat.gcd_dvd_right _ _
  have d3 : d ∣ 4 * (q n - 1) := d2.mul_left 4
  have d4 : d ∣ 4 * (q n - 1) + 1 := key ▸ d1.mul_right (3 * (2 * h n - 1))
  exact Nat.dvd_one.mp ((Nat.dvd_add_right d3).mp d4)

/-- `3 ∣ h` for `n ≥ 1`. -/
theorem three_dvd_h {n : ℕ} (hn : 1 ≤ n) : 3 ∣ h n := by
  unfold h
  exact dvd_pow_self 3 (by omega)

/-- The residues mod three of the exponents of the phase. They are what makes
the derivative of the phase collapse: `Φ'` keeps four terms and `Φ''` keeps one.
[Supplement D, §2] -/
theorem e_mod_three (n : ℕ) : e n % 3 = 1 := by
  have he : e n = 3 * (h n * (h n - 1)) + 1 := by rw [e_eq_three_h_mul]; ring
  omega

theorem a_mod_three (n : ℕ) : a n % 3 = 1 := by
  have ha : a n = 3 * (h n ^ 2 + h n) + 1 := by unfold a; rw [q_eq]; ring
  omega

theorem D_mod_three (n : ℕ) : D n % 3 = 1 := by
  rw [D_eq_e_mul_a, Nat.mul_mod, e_mod_three, a_mod_three]

theorem m_mod_three (n : ℕ) : m n % 3 = 2 := by
  unfold m
  rw [Nat.mul_mod, e_mod_three]
  omega

theorem l_mod_three {n : ℕ} (hn : 1 ≤ n) : l n % 3 = 1 := by
  have := three_dvd_h hn
  unfold l
  rw [Nat.mul_mod, e_mod_three]
  omega

theorem D_sub_one_mod_three (n : ℕ) : (D n - 1) % 3 = 0 := by
  have := D_mod_three n; have := D_sub_one n; omega

theorem m_sub_one_mod_three (n : ℕ) : (m n - 1) % 3 = 1 := by
  have := m_mod_three n; omega

theorem l_sub_one_mod_three {n : ℕ} (hn : 1 ≤ n) : (l n - 1) % 3 = 0 := by
  have := l_mod_three hn; omega

theorem e_sub_one_mod_three (n : ℕ) : (e n - 1) % 3 = 0 := by
  have := e_mod_three n; omega

/-- The order of the Ree group `²G₂(q)`: `q^3 (q^3 + 1)(q - 1)`.
[Ree 1961] -/
def reeOrder (n : ℕ) : ℕ := q n ^ 3 * (q n ^ 3 + 1) * (q n - 1)

/-- The order of the Ree Borel subgroup `B = P ⋊ F_q^*`: `q^3 (q - 1)`. -/
def borelOrder (n : ℕ) : ℕ := q n ^ 3 * (q n - 1)

/-- The Borel subgroup has index `q^3 + 1 = (q+1) D` in the Ree group. -/
theorem reeOrder_eq (n : ℕ) : reeOrder n = borelOrder n * (q n ^ 3 + 1) := by
  unfold reeOrder borelOrder; ring

end Ree
