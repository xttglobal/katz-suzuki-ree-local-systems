/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseBinomialValuationBounds
import Ree.ClusterPhaseExponents
import Mathlib.Tactic

/- Exact algebraic combination of the retained first-chart phase terms,
including the Fourier linear term. -/
namespace Ree
set_option autoImplicit false
variable {K : Type*} [Field K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem phaseLTruncation_eq_power (n : ℕ) (t : K) :
    phaseLTruncation n t = (1 + t) ^ (2 * h n + 1) := by
  have h2 : (1 + t ^ h n) ^ 2 = 1 - t ^ h n + (t ^ h n) ^ 2 := by
    rw [pow_two]
    linear_combination t ^ h n * (two_eq_neg_one (k := K))
  have hf : (1 + t) ^ h n = 1 + t ^ h n := by
    simp only [h, add_pow_char_pow, one_pow]
  rw [phaseLTruncation, ← h2, ← hf, ← pow_mul, Nat.mul_comm (h n) 2, pow_succ']

theorem firstPhaseTruncation_identity (n : ℕ) (s r zeta : K)
    (hs : s ≠ 0) (hr : r ^ q n + r = -s)
    (hz : zeta ^ (q n - 1) = -1) :
    s ^ a n * zeta ^ D n * phaseDTruncation n (r / s) -
      s ^ (3 * h n + 2) * zeta ^ m n * phaseMTruncation n (r / s) -
      s ^ (2 * h n + 1) * zeta ^ l n * phaseLTruncation n (r / s) -
      s * zeta ^ e n * phaseETruncation (r / s) + s ^ a n * (zeta * (1 + r / s)) =
    zeta * (s + r) ^ (3 * h n + 2) + zeta ^ h n * (s + r) ^ (2 * h n + 1) -
      zeta ^ e n * (s + r) := by
  have ht : s * (1 + r / s) = s + r := by field_simp [hs]
  have hp (d : ℕ) : s ^ d * (1 + r / s) ^ d = (s + r) ^ d := by
    rw [← mul_pow, ht]
  have hq : s ^ a n * (r / s) ^ q n = s ^ (3 * h n + 1) * r ^ q n := by
    rw [a, show q n + 3 * h n + 1 = q n + (3 * h n + 1) by omega, pow_add, div_pow]
    field_simp [hs]
  have hR : r ^ q n = -(s + r) := by linear_combination hr
  have hL := phaseLTruncation_eq_power n (r / s)
  have hM : (1 + r / s) ^ 2 * (1 + (r / s) ^ (3 * h n)) =
      (1 + r / s) ^ (3 * h n + 2) := by
    rw [← one_add_pow_three_h, pow_add]
    ring
  rw [clusterPhase_pow_D n zeta hz, clusterPhase_pow_m n zeta hz,
    clusterPhase_pow_l n zeta hz, hL]
  rw [← hp (3 * h n + 2), ← hp (2 * h n + 1), ← ht]
  dsimp only [phaseDTruncation, phaseMTruncation, phaseETruncation]
  rw [← hM]
  have hscaled : s ^ a n * (r / s) ^ q n =
      -s ^ (3 * h n + 2) * (1 + r / s) := by
    rw [hq, hR, ← ht, show 3 * h n + 2 = (3 * h n + 1) + 1 by omega,
      pow_succ s (3 * h n + 1)]
    ring
  linear_combination zeta * (1 + r / s) * hscaled -
    s ^ (3 * h n + 2) * zeta * (1 + r / s) ^ 2 * (two_eq_neg_one (k := K))

end Ree
