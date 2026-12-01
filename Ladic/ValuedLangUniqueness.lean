/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ValuationPerturbation
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

namespace Ladic

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- Lang roots that differ by positive valuation coincide. No Henselian
hypothesis is needed for uniqueness, and the roots themselves may have poles. -/
theorem valued_lang_eq_of_close (v : Valuation K Γ) (p r : ℕ)
    [Fact p.Prime] [CharP K p] (hq : 1 < p ^ r) {x y : K}
    (he : x ^ (p ^ r) - x = y ^ (p ^ r) - y) (hxy : v (x - y) < 1) : x = y := by
  have hz : (x - y) ^ (p ^ r) - (x - y) = 0 := by
    rw [sub_pow_char_pow]
    calc
      _ = (x ^ (p ^ r) - x) - (y ^ (p ^ r) - y) := by ring
      _ = 0 := sub_eq_zero.mpr he
  have hv := valuation_lang_of_lt_one v (p ^ r) hq hxy
  rw [hz, map_zero] at hv
  exact sub_eq_zero.mp (v.zero_iff.mp hv.symm)

end Ladic
