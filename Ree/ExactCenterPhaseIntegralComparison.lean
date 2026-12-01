/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseQuadraticShiftValuation
import Ree.PhaseMonomialShiftBounds
import Ree.RecenterTailStrictThresholds
import Ladic.ValuationBoundedInversePowerTail

namespace Ree
open Polynomial
variable {K G : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero G]

theorem exactCenterPhase_integralComparison (v : Valuation K G) {n : ℕ} (hn : 1 ≤ n)
    (s c d : K) (hs : 1 < v s) (hc : v c = 1)
    (hd : v d ≤ 1 / v s ^ (2 * h n))
    (hcrit : (descentPhase n s).derivative.eval c = 0) :
    v ((descentPhase n s).eval (c + d) - (descentPhase n s).eval c) < 1 := by
  have hh : 3 ≤ h n := by
    unfold h
    simpa only [pow_one] using (pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) hn)
  have hd1 : v d ≤ 1 := hd.trans (div_le_one_of_le₀
    (one_le_pow₀ hs.le) zero_le)
  have ht (j k : ℕ) (error : K) (he : v error ≤ v d ^ k)
      (hk : j < (h n + 1) * k) : v (s ^ j * error) < 1 := by
    apply Ladic.valuation_bounded_inverse_power_tail_lt_one v s d error (2 * h n) j k hs hd he
    exact hk.trans_le (Nat.mul_le_mul_right k (by omega))
  have hD := ht _ _ _ (phase_D_shift_bound v n c d hc hd1) (recenter_D_tail_threshold hn)
  have hM := ht _ _ _ (phase_m_shift_bound v n c d hc hd1) (recenter_m_tail_threshold hn)
  have hL := ht _ _ _ (phase_l_shift_bound v n c d hc hd1) (recenter_l_tail_threshold hn)
  have hE : v (s * ((c + d) ^ e n - c ^ (e n - 1) * (c + d))) < 1 := by
    simpa only [pow_one] using ht 1 _ _
      (phase_e_shift_bound v n c d hc hd1) (recenter_e_tail_threshold hn)
  have herr := phaseQuadraticShift_small v hn s c d hD hM hL hE
  rw [hcrit, zero_mul, sub_zero] at herr
  have hQ : v (s ^ (3 * h n + 2) * c ^ (m n - 2) * d ^ 2) < 1 := by
    have he : v (c ^ (m n - 2) * d ^ 2) ≤ v d ^ 2 := by
      rw [v.map_mul, v.map_pow, hc, one_pow, one_mul, v.map_pow]
    have hp := Ladic.valuation_bounded_inverse_power_tail_lt_one v s d
      (c ^ (m n - 2) * d ^ 2) (2 * h n) (3 * h n + 2) 2 hs hd he (by omega)
    simpa only [mul_assoc] using hp
  have hout := v.map_sub_lt herr hQ
  simpa only [add_sub_cancel_right] using hout

end Ree
