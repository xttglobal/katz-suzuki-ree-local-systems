/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic.Push

@[expose] public section

namespace Ladic

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem valuation_lang_pole (v : Valuation K Γ) (q : ℕ) (hq : 1 < q)
    (x t : K) (he : x ^ q - x = t) (ht : 1 < v t) :
    1 < v x ∧ v x ^ q = v t := by
  have hx : 1 < v x := by
    by_contra! hh
    have hle : v (x ^ q - x) ≤ 1 :=
      v.map_sub_le (by rw [map_pow]; exact pow_le_one₀ zero_le hh) hh
    rw [he] at hle
    exact not_le_of_gt ht hle
  refine ⟨hx, ?_⟩
  rw [← he, v.map_sub_eq_of_lt_left, map_pow]
  rw [map_pow]
  exact lt_self_pow₀ hx hq

/-- Propagate a pole-value identity through a Lang equation with monomial RHS.
All values lie in the original ordered value group. -/
theorem valuation_lang_monomial (v : Valuation K Γ) (q k e d : ℕ)
    (hq : 1 < q) (hk : 0 < k) (x a s r : K)
    (he : x ^ q - x = a ^ k * s) (ha : 1 < v a) (hr : 1 < v r)
    (hae : v a ^ e = v r ^ d) (hs : v s = v r ^ q) :
    1 < v x ∧ v x ^ (q * e) = v r ^ (d * k + q * e) := by
  have ht : 1 < v (a ^ k * s) := by
    rw [map_mul, map_pow, hs]
    exact one_lt_mul_of_lt_of_le (one_lt_pow₀ ha hk.ne') (one_le_pow₀ hr.le)
  obtain ⟨hx, hv⟩ := valuation_lang_pole v q hq x _ he ht
  refine ⟨hx, ?_⟩
  rw [pow_mul, hv, map_mul, map_pow, mul_pow, pow_right_comm (v a) k e, hae, hs]
  simp only [← pow_mul, ← pow_add]

end Ladic
