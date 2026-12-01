/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Elementary nonarchimedean bounds for coordinate perturbations.
These avoid expanding each Ree/Suzuki tower error into separate monomials. -/

namespace Ladic

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

/-- A degree-d monomial times a second coordinate is Lipschitz with bound t^d. -/
theorem valuation_monomial_difference_le (d : ℕ) (x' x y' y : K) (t ε : Γ)
    (hx' : v x' ≤ t) (hx : v x ≤ t) (hy : v y ≤ t)
    (hδx : v (x' - x) ≤ ε) (hδy : v (y' - y) ≤ ε) :
    v (x' ^ d * y' - x ^ d * y) ≤ t ^ d * ε := by
  induction d with
  | zero => simpa only [pow_zero, one_mul] using hδy
  | succ d ih =>
    have he : x' ^ (d + 1) * y' - x ^ (d + 1) * y =
        x' * (x' ^ d * y' - x ^ d * y) + (x' - x) * (x ^ d * y) := by ring
    rw [he]
    apply v.map_add_le
    · rw [map_mul]
      calc
        v x' * v (x' ^ d * y' - x ^ d * y) ≤ t * (t ^ d * ε) :=
          mul_le_mul hx' ih zero_le zero_le
        _ = t ^ (d + 1) * ε := by rw [pow_succ']; ac_rfl
    · simp only [map_mul, map_pow]
      calc
        v (x' - x) * (v x ^ d * v y) ≤ ε * (t ^ d * t) :=
          mul_le_mul hδx (mul_le_mul (pow_le_pow_left₀ zero_le hx d) hy zero_le zero_le)
            zero_le zero_le
        _ = t ^ (d + 1) * ε := by rw [pow_succ]; ac_rfl

theorem valuation_monomial_difference_lt_one (d c : ℕ) (hdc : d < c)
    (x' x y' y : K) (t : Γ) (ht : 1 < t)
    (hx' : v x' ≤ t) (hx : v x ≤ t) (hy : v y ≤ t)
    (hδx : v (x' - x) ≤ (t ^ c)⁻¹) (hδy : v (y' - y) ≤ (t ^ c)⁻¹) :
    v (x' ^ d * y' - x ^ d * y) < 1 := by
  apply (valuation_monomial_difference_le v d x' x y' y t _ hx' hx hy hδx hδy).trans_lt
  rw [← div_eq_mul_inv]
  exact (div_lt_one₀ (pow_pos (zero_lt_one.trans ht) c)).mpr (pow_lt_pow_right₀ ht hdc)

/-- A positive Lang correction has exactly the valuation of its input. -/
theorem valuation_lang_of_lt_one (q : ℕ) (hq : 1 < q) {x : K} (hx : v x < 1) :
    v (x ^ q - x) = v x := by
  by_cases hx₀ : x = 0
  · simp only [hx₀, zero_pow (show q ≠ 0 by omega), sub_zero, map_zero]
  apply v.map_sub_eq_of_lt_right
  rw [map_pow]
  have hpos : 0 < v x := zero_lt_iff.mpr ((v.ne_zero_iff).mpr hx₀)
  simpa only [pow_one] using (pow_lt_pow_right_of_lt_one₀ hpos hx hq)

/-- The first tower generator is bounded by its pole parameter. -/
theorem valuation_lang_root_le (q : ℕ) (hq : 1 < q) {x s : K}
    (he : x ^ q - x = s) (hs : 1 < v s) : v x ≤ v s := by
  by_cases hx : v x ≤ 1
  · exact hx.trans hs.le
  have hx' : 1 < v x := lt_of_not_ge hx
  have hp : v x < v x ^ q := by
    simpa only [pow_one] using (pow_lt_pow_right₀ hx' hq)
  have hv : v s = v x ^ q := by
    rw [← he, v.map_sub_eq_of_lt_left (by simpa only [map_pow] using hp), map_pow]
  rw [hv]
  exact hp.le

end Ladic
