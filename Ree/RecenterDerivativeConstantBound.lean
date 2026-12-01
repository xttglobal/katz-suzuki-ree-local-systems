/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.NormalizedDerivativeLangRemainder

/- The quantitative Hensel constant at the prescribed source c0.
Every derivative error and the shifted Lang residual is included. -/
noncomputable section
namespace Ree
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3]
  [LinearOrderedCommGroupWithZero G]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem recenterNormalizedCoordinate_identity (n : ℕ) (s zeta r : K) (hs : s ≠ 0) :
    zeta * (1 + r / s) - zeta ^ h n / s ^ (h n + 1) =
      zeta * (1 + (r - zeta ^ (h n - 1) / s ^ h n) / s) := by
  have hz : zeta ^ h n = zeta * zeta ^ (h n - 1) := by
    rw [← pow_succ']
    congr 1
    exact (Nat.sub_add_cancel (h_pos n)).symm
  rw [hz, pow_succ]
  field_simp [hs]
  ring

theorem recenterDerivativeConstant_bound {n : ℕ} (hn : 1 ≤ n)
    (v : Valuation K G) (s zeta r : K) (rho : G) (hrho : 1 < rho)
    (hs : s ≠ 0) (hsv : v s = rho ^ q n) (hrv : v r = rho)
    (hz : zeta ^ (q n - 1) = -1) (hzv : v zeta = 1)
    (hr : r ^ q n + r = -s) :
    v ((descentPhase n s).derivative.eval
      (zeta * (1 + r / s) - zeta ^ h n / s ^ (h n + 1)) /
        s ^ (3 * h n + 1)) ≤ rho ^ h n / v s ^ (2 * h n) := by
  let u := zeta ^ (h n - 1) / s ^ h n
  let t := (r - u) / s
  have hslarge : 1 < v s := by
    rw [hsv]
    exact one_lt_pow₀ hrho (q_pos n).ne'
  have hsp (k : ℕ) : 0 < v s ^ k := pow_pos (zero_lt_one.trans hslarge) k
  have huv : v u = 1 / v s ^ h n := by
    dsimp [u]
    rw [map_div₀, map_pow, map_pow, hzv, one_pow]
  have hu : v u ≤ 1 := by
    rw [huv, one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hslarge.le)
  have htv : v t = rho / rho ^ q n := by
    dsimp [t]
    rw [map_div₀, v.map_sub_eq_of_lt_left (hu.trans_lt (by rwa [hrv])), hrv, hsv]
  let L := (s * t) ^ q n + s * t + s + u
  have hst : s * t = r - u := by dsimp [t]; field_simp [hs]
  have hLang : L = (-u) ^ q n := by
    dsimp [L]
    rw [hst, sub_eq_add_neg]
    have hf : (r + -u) ^ q n = r ^ q n + (-u) ^ q n := by
      simp only [q, add_pow_char_pow]
    rw [hf]
    linear_combination hr
  have hL : v L ≤ rho ^ h n / v s ^ (2 * h n) := by
    rw [hLang, map_pow, v.map_neg, huv, div_pow, one_pow, one_div, ← pow_mul]
    apply le_trans (inv_anti₀ (hsp (2 * h n))
      (pow_le_pow_right₀ hslarge.le (by
        have hq := q_ge_twentyseven hn
        nlinarith)))
    rw [← one_div]
    exact (div_le_div_iff_of_pos_right (hsp _)).mpr (one_le_pow₀ hrho.le)
  have hError := normalizedDerivativeLangRemainder_bound hn v s zeta t rho
    hrho hsv htv hzv
  have hFull : v (firstDerivativeNormalized n s zeta t) ≤
      rho ^ h n / v s ^ (2 * h n) := by
    have hb := v.map_add_le hError hL
    change v (firstDerivativeNormalized n s zeta t - L + L) ≤ _ at hb
    simpa only [sub_add_cancel] using hb
  rw [recenterNormalizedCoordinate_identity n s zeta r hs,
    firstDerivativeNormalized_formula hn s zeta t hs hz]
  exact hFull

end Ree
