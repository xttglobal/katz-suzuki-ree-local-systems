/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstIntegralWitt
import Suzuki.ValuedCenterEstimates

/-! The explicit approximate centers in the first extension have integral
center-polynomial error. This proves the omitted-term assertion of
Supplement C1, §3, before Hensel lifting any exact root.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

theorem first_center_approximate_integral (hn : 1 ≤ n)
    (c : SuzukiField n →+* k) (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n
      ((centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).eval
        (firstApproximateCenter k n c z)) ≤ 1 := by
  apply valuation_approximate_center_integral (firstValuation k n) hn
    (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) (firstConstants k n c z) (firstR k n)
  · exact firstValuation_s_gt_one k n
  · exact (map_ne_zero (firstConstants k n c)).mpr hz
  · rw [← map_pow, field_pow_q]
  · exact firstValuation_constants k n c z hz
  · exact firstR_equation k n
  · exact (firstValuation_approximate_center_distance_lt_one k n hn c z hz).le
  · exact firstValuation_approximate_center_distance_sq k n hn c z hz

end Suzuki
