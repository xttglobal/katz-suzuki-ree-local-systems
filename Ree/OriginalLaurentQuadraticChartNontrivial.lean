/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentQuadraticChartKummerRoot
import Ree.LaurentPowerBasis

/- The auxiliary quadratic extension is nontrivial. The pole has odd
exponent q³ in the original tower's explicit value generator, so s*c has
no square root even in that tower. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false

theorem originalClusterS_fullPole_value (n : ℕ) :
    valuation n (originalClusterS n) = valuation n (fullPole n) ^ (q n ^ 3) := by
  calc
    valuation n (originalClusterS n) = valuation n (pole n) := originalClusterS_value n
    _ = valuation n (coordinates n).R ^ q n := (R_value n).2.symm
    _ = (valuation n (fullPole n) ^ (q n ^ 2)) ^ q n :=
      congrArg (fun z => z ^ q n) (fullPole_value_q_sq n).symm
    _ = _ := by rw [← pow_mul, ← pow_succ]

theorem originalPoleTimesCritical_no_square {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) (x : Extension n) :
    x ^ 2 ≠ originalClusterS n *
      ((originalExactCriticalCenter hn eta a : firstField n) : Extension n) := by
  intro he
  have hc : valuation n ((originalExactCriticalCenter hn eta a : firstField n) : Extension n) = 1 :=
    originalExactCriticalCenter_value hn eta a
  have hs : 1 < valuation n (originalClusterS n) := originalFirstClusterS_value_gt_one n
  have hxv : valuation n x ^ 2 = valuation n (originalClusterS n) := by
    have hv := congrArg (valuation n) he
    rwa [map_pow, map_mul, hc, mul_one] at hv
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_pow (by decide)] at hxv
    exact (ne_of_gt (zero_lt_one.trans hs)) hxv.symm
  obtain ⟨k, hk⟩ := valuation_exists_fullPole_zpow n x hx
  let rho := valuation n (fullPole n)
  have hp : 1 < rho := fullPole_value_gt_one n
  have hpow : rho ^ (k * 2) = rho ^ ((q n ^ 3 : ℕ) : ℤ) := by
    calc
      rho ^ (k * 2) = (rho ^ k) ^ (2 : ℤ) := zpow_mul rho k 2
      _ = (rho ^ k) ^ 2 := zpow_natCast (rho ^ k) 2
      _ = valuation n x ^ 2 := congrArg (fun z => z ^ 2) hk.symm
      _ = valuation n (originalClusterS n) := hxv
      _ = rho ^ (q n ^ 3) := originalClusterS_fullPole_value n
      _ = _ := (zpow_natCast rho (q n ^ 3)).symm
  have hkeq : k * 2 = ((q n ^ 3 : ℕ) : ℤ) :=
    (zpow_right_inj₀ (zero_lt_one.trans hp) (ne_of_gt hp)).mp hpow
  obtain ⟨j, hj⟩ := (odd_q n).pow (n := 3)
  omega

theorem originalFirstPoleTimesCritical_no_square {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) (x : firstField n) :
    x ^ 2 ≠ originalFirstClusterS n * originalExactCriticalCenter hn eta a := by
  intro he
  apply originalPoleTimesCritical_no_square hn eta a (x : Extension n)
  exact congrArg (firstField n).subtype he

theorem originalQuadraticChartField_degree_two {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Module.finrank (firstField n) (originalQuadraticChartField hn eta a) = 2 := by
  have hle := originalQuadraticChartField_degree_le_two hn eta a
  have hpos := Module.finrank_pos (R := firstField n) (M := originalQuadraticChartField hn eta a)
  have hne : Module.finrank (firstField n) (originalQuadraticChartField hn eta a) ≠ 1 := by
    intro he
    have hbij := (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp he
    obtain ⟨x, hx⟩ := hbij.2 (originalQuadraticChartKummerRoot hn eta a)
    apply originalFirstPoleTimesCritical_no_square hn eta a x
    apply (algebraMap (firstField n) (originalQuadraticChartField hn eta a)).injective
    rw [map_pow, hx, originalQuadraticChartKummerRoot_square, map_mul]
    rfl
  omega

end Ree.LaurentTower
