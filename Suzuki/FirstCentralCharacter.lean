/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstValueBasis
import Suzuki.ScalarTower

/-! Ordinary Artin–Schreier nontriviality of every nonzero central
character of the second tower. The proof uses the discrete valuation of the
first extension and an explicit Frobenius-sum coboundary.
-/

namespace Suzuki

theorem central_phase_as_reduction {K : Type*} [CommRing K] [CharP K 2]
    (n : ℕ) (z R s : K) (hz : z ^ q n = z) (hR : R ^ q n + R = s) :
    z * R ^ h n * s = z * R ^ (h n + 1) + z ^ (2 * h n) * R ^ (2 * h n + 1) +
      ((frobeniusSum n (z ^ (2 * h n) * R ^ (2 * h n + 1))) ^ 2 +
        frobeniusSum n (z ^ (2 * h n) * R ^ (2 * h n + 1))) := by
  rw [frobeniusSum_sq_add]
  change _ = _ + ((z ^ (2 * h n) * R ^ (2 * h n + 1)) ^ h n + _)
  have hp : (z ^ (2 * h n) * R ^ (2 * h n + 1)) ^ h n = z * R ^ (q n + h n) := by
    rw [mul_pow, twice_h_power_h n z hz, ← pow_mul]
    congr 1
    congr 1
    rw [q_eq]
    ring
  rw [hp, ← hR, pow_add]
  ring_nf
  simp [CharTwo.two_eq_zero]

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

theorem first_odd_pole_not_AS (m : ℕ) (x : FirstExtension k n)
    (hx : firstValuation k n x = firstValuation k n (firstR k n) ^ (2 * m + 1)) :
    ¬ ∃ y : FirstExtension k n, y ^ 2 + y = x := by
  rintro ⟨y, hy⟩
  have hxgt : 1 < firstValuation k n x := by
    rw [hx]
    exact one_lt_pow₀ (firstValuation_R_gt_one k n) (by omega)
  have hygt : 1 < firstValuation k n y := by
    by_contra hh
    have hyle := le_of_not_gt hh
    have hval : firstValuation k n (y ^ 2 + y) ≤ 1 :=
      (firstValuation k n).map_add_le (by rw [map_pow]; exact pow_le_one₀ zero_le hyle) hyle
    rw [hy] at hval
    exact (not_le_of_gt hxgt) hval
  have hy₀ : y ≠ 0 := (firstValuation k n).ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hygt))
  obtain ⟨j, hj⟩ := firstValuation_exists_R_zpow k n y hy₀
  have hysq : firstValuation k n y < firstValuation k n (y ^ 2) := by
    rw [map_pow, pow_two]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hygt (lt_trans zero_lt_one hygt)
  have hval := (firstValuation k n).map_add_eq_of_lt_left hysq
  rw [hy, hx, map_pow, hj] at hval
  simp only [← zpow_natCast, ← zpow_mul] at hval
  have he := (zpow_right_strictMono₀ (firstValuation_R_gt_one k n)).injective hval
  push_cast at he
  omega

noncomputable def firstReducedCentralPhase (c : SuzukiField n →+* k) (z : SuzukiField n) : FirstExtension k n :=
  firstConstants k n c z * firstR k n ^ (h n + 1) +
    firstConstants k n c z ^ (2 * h n) * firstR k n ^ (2 * h n + 1)

theorem firstReducedCentralPhase_value (c : SuzukiField n →+* k) (z : SuzukiField n) (hz : z ≠ 0) :
    firstValuation k n (firstReducedCentralPhase k n c z) =
      firstValuation k n (firstR k n) ^ (2 * h n + 1) := by
  have hv₁ : firstValuation k n (firstConstants k n c z * firstR k n ^ (h n + 1)) =
      firstValuation k n (firstR k n) ^ (h n + 1) := by
    rw [map_mul, map_pow, firstValuation_constants k n c z hz, one_mul]
  have hv₂ : firstValuation k n (firstConstants k n c z ^ (2 * h n) * firstR k n ^ (2 * h n + 1)) =
      firstValuation k n (firstR k n) ^ (2 * h n + 1) := by
    rw [map_mul, map_pow, map_pow, firstValuation_constants k n c z hz, one_pow, one_mul]
  have hlt : firstValuation k n (firstConstants k n c z * firstR k n ^ (h n + 1)) <
      firstValuation k n (firstConstants k n c z ^ (2 * h n) * firstR k n ^ (2 * h n + 1)) := by
    rw [hv₁, hv₂]
    exact pow_lt_pow_right₀ (firstValuation_R_gt_one k n) (by have := h_pos n; omega)
  exact ((firstValuation k n).map_add_eq_of_lt_right hlt).trans hv₂

theorem first_central_character_nontrivial (c : SuzukiField n →+* k)
    (z : SuzukiField n) (hz : z ≠ 0) :
    ¬ ∃ y : FirstExtension k n, y ^ 2 + y =
      firstConstants k n c z * (firstR k n ^ h n *
        algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) := by
  rintro ⟨y, hy⟩
  let u := frobeniusSum n (firstConstants k n c z ^ (2 * h n) * firstR k n ^ (2 * h n + 1))
  have hr := central_phase_as_reduction n (firstConstants k n c z) (firstR k n)
    (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))
    (firstConstants_pow_q k n c z) (firstR_equation k n)
  apply first_odd_pole_not_AS k n (h n) (firstReducedCentralPhase k n c z)
    (firstReducedCentralPhase_value k n c z hz)
  refine ⟨y + u, ?_⟩
  change (y + u) ^ 2 + (y + u) =
    firstConstants k n c z * firstR k n ^ (h n + 1) +
      firstConstants k n c z ^ (2 * h n) * firstR k n ^ (2 * h n + 1)
  have hred : y ^ 2 + y = firstReducedCentralPhase k n c z + (u ^ 2 + u) := by
    rw [hy, ← mul_assoc]
    exact hr
  rw [CharTwo.add_sq]
  have heq : y ^ 2 + u ^ 2 + (y + u) = (y ^ 2 + y) + (u ^ 2 + u) := by ring
  rw [heq, hred, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rfl

end Suzuki
