/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseMonomialShiftBlocks
import Ree.RecenterTailStrictThresholds
import Ladic.ValuationBoundedInversePowerTail
import Ladic.ValuationPolynomialStrictScaledBlock

/- Whole-polynomial strict coefficient bounds at the quadratic radius.
The four nonlinear blocks start at q, 3h, h and 3h. -/
noncomputable section
namespace Ree
open Polynomial
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero G]

def quadraticChartBlock (s c b : K) (j k N t : ℕ) : K[X] :=
  C (s ^ j) * ((C (c ^ k) + C (b ^ k) * X ^ k) ^ N - (C (c ^ k)) ^ N) *
    (C c + C b * X) ^ t

theorem quadraticChartScale_inversePower_bound (v : Valuation K G) {n : ℕ}
    (s b : K) (hs : 1 < v s) (hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2)) :
    v b ≤ 1 / v s ^ (h n + 1) := by
  apply (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
  rw [hb, div_pow, one_pow, ← pow_mul, one_div, one_div]
  exact (inv_le_inv₀ (pow_pos (zero_lt_one.trans hs) _) (pow_pos (zero_lt_one.trans hs) _)).mpr
    (pow_le_pow_right₀ hs.le (by omega))

theorem quadraticChartBlock_coeff_small (v : Valuation K G) {n : ℕ}
    (s c b : K) (hs : 1 < v s) (hc : v c = 1)
    (hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2))
    (j k N t i : ℕ) (hk : j < (h n + 1) * k) :
    v ((quadraticChartBlock s c b j k N t).coeff i) < 1 := by
  have hbp := quadraticChartScale_inversePower_bound v s b hs hb
  have hb1 : v b ≤ 1 := hbp.trans (div_le_one_of_le₀ (one_le_pow₀ hs.le) zero_le)
  have hsmall : v (s ^ j * b ^ k) < 1 :=
    Ladic.valuation_bounded_inverse_power_tail_lt_one v s b (b ^ k)
      (h n + 1) j k hs hbp (by rw [map_pow]) hk
  have htail : (C c + C b * X : K[X]) ^ t ∈ Ladic.valuationPolynomialRing v := by
    let O := Ladic.valuationPolynomialRing v
    exact O.pow_mem (O.add_mem (Ladic.valuationPolynomialRing_C v c hc.le)
      (O.mul_mem (Ladic.valuationPolynomialRing_C v b hb1)
        (Ladic.valuationPolynomialRing_X v))) t
  exact Ladic.valuationPolynomial_strictScaledBlock v (c ^ k) (b ^ k) (s ^ j) N k
    ((C c + C b * X) ^ t) (by rw [map_pow, hc, one_pow])
    (by rw [map_pow]; exact pow_le_one₀ zero_le hb1) hsmall htail i

def quadraticChartRemainder (n : ℕ) (s c b : K) : K[X] :=
  quadraticChartBlock s c b (a n) (q n) (q n - 1) 1 -
    quadraticChartBlock s c b (3 * h n + 2) (3 * h n) (q n - h n - 1) 2 -
    quadraticChartBlock s c b (2 * h n + 1) (h n) (2 * q n - 3 * h n - 1) 1 -
    quadraticChartBlock s c b 1 (3 * h n) (h n - 1) 1

theorem quadraticChartRemainder_coeff_small (v : Valuation K G) {n : ℕ} (hn : 1 ≤ n)
    (s c b : K) (hs : 1 < v s) (hc : v c = 1)
    (hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2)) (i : ℕ) :
    v ((quadraticChartRemainder n s c b).coeff i) < 1 := by
  simp only [quadraticChartRemainder, coeff_sub]
  exact v.map_sub_lt (v.map_sub_lt (v.map_sub_lt
    (quadraticChartBlock_coeff_small v s c b hs hc hb _ _ _ _ i (recenter_D_tail_threshold hn))
    (quadraticChartBlock_coeff_small v s c b hs hc hb _ _ _ _ i (recenter_m_tail_threshold hn)))
    (quadraticChartBlock_coeff_small v s c b hs hc hb _ _ _ _ i (recenter_l_tail_threshold hn)))
    (quadraticChartBlock_coeff_small v s c b hs hc hb _ _ _ _ i (recenter_e_tail_threshold hn))

end Ree
