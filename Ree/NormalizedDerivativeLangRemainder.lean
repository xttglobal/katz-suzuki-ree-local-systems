/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.FirstDerivativeNormalizedFormula
import Ree.DerivativeBinomialTailBounds
import Ree.DerivativeTailStrictThresholds
import Ladic.ValuationWeightedRatioTail

/- The source equation (1), uniformly for every argument with the
first-coordinate valuation. The dominant error is the l block. -/
noncomputable section
namespace Ree
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3]
  [LinearOrderedCommGroupWithZero G]

theorem normalizedDerivativeLangRemainder_formula (n : ℕ) (s zeta t : K) :
    firstDerivativeNormalized n s zeta t -
      ((s * t) ^ q n + s * t + s + zeta ^ (h n - 1) / s ^ h n) =
    s ^ q n * (1 - (1 + t ^ q n) ^ (q n - 1) - t ^ q n) +
      s * ((1 + t) * ((1 + t ^ (3 * h n)) ^ (q n - h n - 1) - 1)) +
      zeta ^ (h n - 1) / s ^ h n *
        ((1 + t ^ h n) ^ (2 * q n - 3 * h n - 1) - 1) -
      zeta ^ (e n - 1) / s ^ (3 * h n) *
        (1 + t ^ (3 * h n)) ^ (h n - 1) := by
  dsimp [firstDerivativeNormalized]
  rw [mul_pow]
  ring

theorem normalizedDerivativeLangRemainder_bound {n : ℕ} (hn : 1 ≤ n)
    (v : Valuation K G) (s zeta t : K) (rho : G) (hrho : 1 < rho)
    (hs : v s = rho ^ q n) (ht : v t = rho / rho ^ q n) (hz : v zeta = 1) :
    v (firstDerivativeNormalized n s zeta t -
      ((s * t) ^ q n + s * t + s + zeta ^ (h n - 1) / s ^ h n)) ≤
      rho ^ h n / v s ^ (2 * h n) := by
  have hsv : 1 < v s := by rw [hs]; exact one_lt_pow₀ hrho (q_pos n).ne'
  have hsp (k : ℕ) : 0 < v s ^ k := pow_pos (zero_lt_one.trans hsv) k
  have htv : v t ≤ 1 := by
    rw [ht]
    exact div_le_one_of_le₀ (le_self_pow₀ hrho.le (q_pos n).ne') zero_le
  let target := rho ^ h n / v s ^ (2 * h n)
  have htarget : 1 / v s ^ (2 * h n) ≤ target :=
    (div_le_div_iff_of_pos_right (hsp _)).mpr (one_le_pow₀ hrho.le)
  have hscaled (error : K) (he : v (s ^ (2 * h n) * error) < 1) : v error ≤ target := by
    rw [map_mul, map_pow] at he
    apply le_trans _ htarget
    exact (le_div_iff₀ (hsp _)).mpr (by simpa only [mul_comm] using he.le)
  have hD : v (s ^ q n *
      (1 - (1 + t ^ q n) ^ (q n - 1) - t ^ q n)) ≤ target := by
    apply hscaled
    have he := Ladic.valuation_weighted_ratio_tail_lt_one v s t
      (1 - (1 + t ^ q n) ^ (q n - 1) - t ^ q n) rho
      (q n) (q n + 2 * h n) (2 * q n) hrho hs ht
      (derivative_D_tail_bound v n t htv) (derivative_D_strict_threshold hn)
    rw [pow_add] at he
    simpa only [mul_assoc, mul_comm, mul_left_comm] using he
  have hM : v (s * ((1 + t) *
      ((1 + t ^ (3 * h n)) ^ (q n - h n - 1) - 1))) ≤ target := by
    apply hscaled
    have he := Ladic.valuation_weighted_ratio_tail_lt_one v s t
      ((1 + t) * ((1 + t ^ (3 * h n)) ^ (q n - h n - 1) - 1)) rho
      (q n) (2 * h n + 1) (3 * h n) hrho hs ht
      (derivative_m_tail_bound v n t htv) (phase_l_tail_strict_threshold hn)
    rw [pow_succ] at he
    simpa only [mul_assoc, mul_comm, mul_left_comm] using he
  have hL : v (zeta ^ (h n - 1) / s ^ h n *
      ((1 + t ^ h n) ^ (2 * q n - 3 * h n - 1) - 1)) ≤ target := by
    have hb := Ladic.valuation_one_add_pow_sub_one_le v (2 * q n - 3 * h n - 1)
      (t ^ h n) (by rw [map_pow]; exact pow_le_one₀ zero_le htv)
    rw [v.map_pow] at hb
    rw [map_mul, map_div₀, map_pow, map_pow, hz, one_pow]
    calc
      _ ≤ 1 / v s ^ h n * v t ^ h n := mul_le_mul_left' hb _
      _ = target := by
        dsimp [target]
        rw [ht, ← hs, div_pow, show 2 * h n = h n + h n by omega, pow_add]
        simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
        ac_rfl
  have hE : v (zeta ^ (e n - 1) / s ^ (3 * h n) *
      (1 + t ^ (3 * h n)) ^ (h n - 1)) ≤ target := by
    rw [map_mul, map_div₀, map_pow, map_pow, hz, one_pow]
    apply le_trans (mul_le_mul_left' (derivative_e_block_integral v n t htv) _)
    rw [mul_one]
    apply le_trans _ htarget
    rw [one_div, one_div]
    exact inv_anti₀ (hsp _) (pow_le_pow_right₀ hsv.le (by omega))
  rw [normalizedDerivativeLangRemainder_formula]
  exact v.map_sub_le (v.map_add_le (v.map_add_le hD hM) hL) hE

end Ree
