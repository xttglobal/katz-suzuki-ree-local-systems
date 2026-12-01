/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentFullDegree
public import Ladic.ValuationPowerBasis

@[expose] public section

namespace Ree.LaurentTower

theorem base_value_fullPole (n : ℕ) (b : Base n) (hb : b ≠ 0) :
    ∃ k : ℤ, valuation n (algebraMap (Base n) (Extension n) b) =
      valuation n (fullPole n) ^ (((q n ^ 3 * (q n - 1) : ℕ) : ℤ) * k) := by
  obtain ⟨k, hk⟩ := base_value_exists_quotient_zpow n b hb
  refine ⟨k, ?_⟩
  calc
    _ = valuation n (algebraMap (Base n) (Extension n) (quotient n)) ^ k := hk
    _ = _ := by rw [← fullPole_value_power n, ← zpow_natCast, ← zpow_mul]

noncomputable def fullPowerBasis (n : ℕ) : PowerBasis (Base n) (Extension n) :=
  Ladic.valuationPowerBasis (valuation n) (fullPole n) (q n ^ 3 * (q n - 1))
    (fullPole_value_gt_one n) (base_value_fullPole n) (full_degree n).symm

theorem fullPole_generates (n : ℕ) :
    Algebra.adjoin (Base n) ({fullPole n} : Set (Extension n)) = ⊤ :=
  (fullPowerBasis n).adjoin_gen_eq_top

theorem valuation_exists_fullPole_zpow (n : ℕ) (x : Extension n) (hx : x ≠ 0) :
    ∃ k : ℤ, valuation n x = valuation n (fullPole n) ^ k :=
  Ladic.valuation_powerBasis_exists_zpow (valuation n) (fullPole n)
    (q n ^ 3 * (q n - 1)) (fullPole_value_gt_one n) (base_value_fullPole n)
    (full_degree n).symm x hx

end Ree.LaurentTower
