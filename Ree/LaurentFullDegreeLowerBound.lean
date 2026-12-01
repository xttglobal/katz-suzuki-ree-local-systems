/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentHigherAuxiliaryValues
public import Ree.LaurentWildDegreeBound

@[expose] public section

namespace Ree.LaurentTower

noncomputable def fullPole (n : ℕ) : Extension n := auxiliary₈ n / auxiliary₆ n

theorem fullPole_value_q_sq (n : ℕ) :
    valuation n (fullPole n) ^ (q n ^ 2) = valuation n (coordinates n).R := by
  rw [fullPole, map_div₀, div_pow, (auxiliary₈_value n).2, (auxiliary₆_value n).2,
    pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans (R_value n).1)))]

theorem fullPole_value_gt_one (n : ℕ) : 1 < valuation n (fullPole n) := by
  by_contra! hh
  have hp := pow_le_one₀ (n := q n ^ 2) zero_le hh
  rw [fullPole_value_q_sq] at hp
  exact not_le_of_gt (R_value n).1 hp

theorem fullPole_value_power (n : ℕ) :
    valuation n (fullPole n) ^ (q n ^ 3 * (q n - 1)) =
      valuation n (algebraMap (Base n) (Extension n) (quotient n)) := by
  rw [pow_succ (q n) 2, pow_mul, pow_mul, fullPole_value_q_sq,
    (R_value n).2, (pole_value n).2]

theorem full_degree_lower_bound (n : ℕ) :
    q n ^ 3 * (q n - 1) ≤ Module.finrank (Base n) (Extension n) := by
  apply Ladic.finrank_ge_of_valuation_powers (valuation n) (fullPole n)
    (q n ^ 3 * (q n - 1)) (fullPole_value_gt_one n)
  intro b hb
  obtain ⟨k, hk⟩ := base_value_exists_quotient_zpow n b hb
  refine ⟨k, ?_⟩
  calc
    _ = valuation n (algebraMap (Base n) (Extension n) (quotient n)) ^ k := hk
    _ = _ := by rw [← fullPole_value_power n, ← zpow_natCast, ← zpow_mul]

end Ree.LaurentTower
