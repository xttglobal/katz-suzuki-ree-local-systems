/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.TwoGroupHeisenberg

@[expose] public section

/-! **Suzuki's norm form.**

`N(a,b) = a^(θ+2) + a b + b^θ` is the `(4,1)` entry of `S(a,b)`.  It is the
anisotropic form that makes `Sz(q)` work: it vanishes only at `(0,0)`, and the
reason is exactly the reason the Suzuki groups exist at all -- `q = 2^(2n+1)`
has odd exponent, so the absolute trace of `1` is `1`.

Writing `b = a^(θ+1) c` for `a ≠ 0` gives `N = a^(θ+2) (1 + c + c^θ)`, and
`c^θ + c = 1` is impossible because the absolute trace kills the left side and
sends `1` to `1`.
-/

namespace Suzuki

variable {n : ℕ}

/-- Suzuki's norm form, the `(4,1)` entry of `S(a,b)`. -/
noncomputable def suzukiNorm (n : ℕ) (a b : SuzukiField n) : SuzukiField n :=
  a ^ (suzukiTheta n + 2) + a * b + b ^ suzukiTheta n

theorem suzukiNorm_eq (a b : SuzukiField n) :
    suzukiNorm n a b = a ^ suzukiTheta n * a ^ 2 + a * b + b ^ suzukiTheta n := by
  unfold suzukiNorm
  rw [← pow_add]

theorem pow_theta_succ (a : SuzukiField n) :
    (a ^ (suzukiTheta n + 1)) ^ suzukiTheta n = a ^ suzukiTheta n * a ^ 2 := by
  rw [pow_succ, mul_pow, pow_suzukiTheta_suzukiTheta]
  ring

/-- The norm is unchanged by inversion in the Suzuki 2-group. -/
theorem suzukiNorm_inv (a b : SuzukiField n) :
    suzukiNorm n a (b + a ^ (suzukiTheta n + 1)) = suzukiNorm n a b := by
  rw [suzukiNorm_eq, suzukiNorm_eq, add_pow_suzukiTheta, pow_theta_succ]
  have h2 : (2 : SuzukiField n) = 0 := CharTwo.two_eq_zero
  rw [pow_succ]
  linear_combination (a * a ^ suzukiTheta n * a) * h2

/-- The `θ`-th power of the norm. -/
theorem suzukiNorm_pow_theta (a b : SuzukiField n) :
    (suzukiNorm n a b) ^ suzukiTheta n
      = a ^ 2 * (a ^ suzukiTheta n) ^ 2 + a ^ suzukiTheta n * b ^ suzukiTheta n + b ^ 2 := by
  rw [suzukiNorm_eq, add_pow_suzukiTheta, add_pow_suzukiTheta, mul_pow, mul_pow,
    pow_suzukiTheta_suzukiTheta, pow_suzukiTheta_suzukiTheta]
  ring

/-- **The norm is anisotropic.** -/
theorem suzukiNorm_ne_zero {a b : SuzukiField n} (hab : ¬(a = 0 ∧ b = 0)) :
    suzukiNorm n a b ≠ 0 := by
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    have hb : b ≠ 0 := by
      intro hb; exact hab ⟨rfl, hb⟩
    rw [suzukiNorm_eq]
    have hth : suzukiTheta n ≠ 0 := by
      rw [suzukiTheta_eq]
      exact (Nat.two_pow_pos (n + 1)).ne'
    simpa [zero_pow hth] using pow_ne_zero (suzukiTheta n) hb
  · intro hN
    set c : SuzukiField n := b * (a ^ (suzukiTheta n + 1))⁻¹ with hc
    have hane : a ^ (suzukiTheta n + 1) ≠ 0 := pow_ne_zero _ ha
    have hb : b = a ^ (suzukiTheta n + 1) * c := by
      rw [hc, mul_comm b, ← mul_assoc, mul_inv_cancel₀ hane, one_mul]
    have hfac : suzukiNorm n a b
        = a ^ suzukiTheta n * a ^ 2 * (1 + c + c ^ suzukiTheta n) := by
      rw [suzukiNorm_eq, hb, mul_pow, pow_theta_succ]
      ring
    rw [hfac] at hN
    have ha2 : a ^ suzukiTheta n * a ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ ha)
    have hone : 1 + c + c ^ suzukiTheta n = 0 := by
      rcases mul_eq_zero.mp hN with h | h
      · exact absurd h ha2
      · exact h
    have htr : absTrace n (1 + c + c ^ suzukiTheta n) = 0 := by rw [hone, absTrace_zero]
    rw [absTrace_add, absTrace_add, absTrace_one] at htr
    have hcc : absTrace n (c ^ suzukiTheta n) = absTrace n c := by
      rw [suzukiTheta_eq]
      exact absTrace_pow_two_pow c (n + 1)
    rw [hcc] at htr
    have : (1 : SuzukiField n) = 0 := by
      have := htr
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
      exact this
    exact one_ne_zero this

end Suzuki
