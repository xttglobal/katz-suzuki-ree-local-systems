/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.BinomialGap
import Suzuki.ValuedCenterEstimates

/-! Isolate both leading nonlinear terms of the Suzuki exponent. The
remaining polynomial is divisible by the fourth h-th power, uniformly
including the endpoint h = 2.
-/

namespace Suzuki

variable {R : Type*} [CommRing R] [CharP R 2]

theorem odd_binomial_gap (m : ℕ) (hm : Odd m) (a t : R) :
    t ^ 2 ∣ (a + t) ^ m - a ^ m - a ^ (m - 1) * t := by
  obtain ⟨j, rfl⟩ := hm
  have he : (a + t) ^ (2 * j + 1) - a ^ (2 * j + 1) - a ^ (2 * j + 1 - 1) * t =
      ((a ^ 2 + t ^ 2) ^ j - (a ^ 2) ^ j) * (a + t) := by
    simp only [Nat.add_sub_cancel]
    rw [pow_succ (a + t) (2 * j), pow_succ a (2 * j), pow_mul (a + t) 2 j, CharTwo.add_sq, pow_mul a 2 j]
    ring
  rw [he]
  apply dvd_mul_of_dvd_left
  convert sub_dvd_pow_sub_pow (a ^ 2 + t ^ 2) (a ^ 2) j using 1
  ring

theorem h_sub_one_odd {n : ℕ} (hn : 1 ≤ n) : Odd (h n - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨h j - 1, ?_⟩
  have hh := h_pos j
  simp only [h, pow_succ] at *
  omega

theorem binomial_leading_gap {n : ℕ} (hn : 1 ≤ n) (a t : R) :
    t ^ (4 * h n) ∣ (a + t) ^ e n - a ^ e n - a ^ (e n - 1) * t -
      a ^ (e n - (2 * h n + 1)) * t ^ (2 * h n) * (a + t) := by
  have hh := h_ge_two hn
  have he : e n - (2 * h n + 1) = 2 * h n * (h n - 2) := by
    have heq := e_add_twice_h n
    rw [q_eq] at heq
    have hsub := Nat.sub_add_cancel hh
    have hex : e n = 2 * h n * (h n - 2) + (2 * h n + 1) := by nlinarith
    rw [hex, Nat.add_sub_cancel]
  have hg := odd_binomial_gap (h n - 1) (h_sub_one_odd hn) (a ^ (2 * h n)) (t ^ (2 * h n))
  have hpow : (t ^ (2 * h n)) ^ 2 = t ^ (4 * h n) := by rw [← pow_mul]; congr 1; omega
  rw [hpow] at hg
  have hid : (a + t) ^ e n - a ^ e n - a ^ (e n - 1) * t -
      a ^ (e n - (2 * h n + 1)) * t ^ (2 * h n) * (a + t) =
      ((a ^ (2 * h n) + t ^ (2 * h n)) ^ (h n - 1) -
        (a ^ (2 * h n)) ^ (h n - 1) - (a ^ (2 * h n)) ^ (h n - 1 - 1) * t ^ (2 * h n)) * (a + t) := by
    rw [he, e_eq, Nat.add_sub_cancel]
    rw [pow_succ (a + t) (2 * h n * (h n - 1)), pow_succ a (2 * h n * (h n - 1)),
      pow_mul (a + t) (2 * h n) (h n - 1), add_pow_twice_h]
    simp only [pow_mul, Nat.sub_sub]
    ring
  rw [hid]
  exact dvd_mul_of_dvd_left hg _

theorem valuation_binomial_leading_gap {K Γ : Type*} [Field K] [CharP K 2]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {n : ℕ} (hn : 1 ≤ n)
    (a t : K) (ha : v a ≤ 1) (ht : v t ≤ 1) :
    v ((a + t) ^ e n - a ^ e n - a ^ (e n - 1) * t -
      a ^ (e n - (2 * h n + 1)) * t ^ (2 * h n) * (a + t)) ≤ v t ^ (4 * h n) := by
  letI : CharP v.integer 2 := v.integer.subtype.charP Subtype.val_injective 2
  let a₀ : v.integer := ⟨a, ha⟩
  let t₀ : v.integer := ⟨t, ht⟩
  obtain ⟨d, hd⟩ := binomial_leading_gap hn a₀ t₀
  have hd' := congrArg (fun x : v.integer => (x : K)) hd
  change (a + t) ^ e n - a ^ e n - a ^ (e n - 1) * t -
    a ^ (e n - (2 * h n + 1)) * t ^ (2 * h n) * (a + t) = t ^ (4 * h n) * (d : K) at hd'
  rw [hd', map_mul, map_pow]
  simpa only [mul_one] using mul_le_mul_right d.property (v t ^ (4 * h n))

end Suzuki
