/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationPowerBasis
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.Extension

/-! Sharp quadratic value powers yield a discrete valuation and a real
normalization preserving all comparisons. The generic calculations keep
finite-field extension dictionaries out of valuation arithmetic. -/
noncomputable section
namespace Ladic
open MonoidWithZeroHom
set_option autoImplicit false
variable {L Gamma : Type*} [Field L] [LinearOrderedCommGroupWithZero Gamma]
  (v : Valuation L Gamma)

theorem kummerSquare_valuation (x s c : L) (hx : x ^ 2 = s * c) (hc : v c = 1) :
    v x ^ 2 = v s := by
  rw [← map_pow, hx, map_mul, hc, mul_one]

theorem oddKummer_valuePole_square (x r : L) (q : ℕ) (hq : Odd q)
    (hr : v r ≠ 0) (hx : v x ^ 2 = v r ^ q) :
    v (x / r ^ ((q - 1) / 2)) ^ 2 = v r := by
  have hhalf : ((q - 1) / 2) * 2 = q - 1 := by obtain ⟨j, hj⟩ := hq; omega
  have hqpos : 0 < q := hq.pos
  rw [map_div₀, map_pow, div_pow, ← pow_mul, hx, hhalf]
  have he : q - 1 + 1 = q := Nat.sub_add_cancel hqpos
  calc
    v r ^ q / v r ^ (q - 1) = (v r ^ (q - 1) * v r) / v r ^ (q - 1) := by
      rw [← pow_succ, he]
    _ = v r := mul_div_cancel_left₀ (v r) (pow_ne_zero _ hr)

theorem squareValuePole_base_values {B : Type*} [Field B] [Algebra B L]
    (w : L) (r : B) (hsq : v w ^ 2 = v (algebraMap B L r))
    (hbase : ∀ x : B, x ≠ 0 → ∃ k : ℤ, v (algebraMap B L x) = v (algebraMap B L r) ^ k)
    (x : B) (hx : x ≠ 0) :
    ∃ k : ℤ, v (algebraMap B L x) = v w ^ ((2 : ℤ) * k) := by
  obtain ⟨k, hk⟩ := hbase x hx
  refine ⟨k, ?_⟩
  rw [← hsq, ← zpow_natCast, ← zpow_mul] at hk
  exact hk

theorem extendingValuation_value_power {B Delta : Type*} [Field B] [Algebra B L]
    [LinearOrderedCommGroupWithZero Delta] (vB : Valuation B Delta) [vB.HasExtension v]
    (s r : B) (q : ℕ) (h : vB s = vB r ^ q) :
    v (algebraMap B L s) = v (algebraMap B L r) ^ q := by
  have he : vB s = vB (r ^ q) := by simpa only [map_pow] using h
  simpa only [map_pow] using (Valuation.HasExtension.val_map_eq_iff vB v s (r ^ q)).mpr he

theorem extendingValuation_value_powers {B Delta : Type*} [Field B] [Algebra B L]
    [LinearOrderedCommGroupWithZero Delta] (vB : Valuation B Delta) [vB.HasExtension v]
    (r : B) (hbase : ∀ x : B, x ≠ 0 → ∃ k : ℤ, vB x = vB r ^ k)
    (x : B) (hx : x ≠ 0) :
    ∃ k : ℤ, v (algebraMap B L x) = v (algebraMap B L r) ^ k := by
  obtain ⟨k, hk⟩ := hbase x hx
  have he : vB x = vB (r ^ k) := by simpa only [map_zpow₀] using hk
  refine ⟨k, ?_⟩
  simpa only [map_zpow₀] using (Valuation.HasExtension.val_map_eq_iff vB v x (r ^ k)).mpr he

def valuationValuePoleGenerator (w : L) (hw : 1 < v w) : Gammaˣ :=
  Units.mk0 (v w)⁻¹ (inv_ne_zero (ne_of_gt (zero_lt_one.trans hw)))

theorem discreteValuationOfValuePowers (w : L) (hw : 1 < v w)
    (hsurj : Function.Surjective v) (hpowers : ∀ x : L, x ≠ 0 → ∃ k : ℤ, v x = v w ^ k) :
    v.IsRankOneDiscrete := by
  have hgen : Subgroup.zpowers (valuationValuePoleGenerator v w hw) = ⊤ := by
    ext gamma
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨x, hx⟩ := hsurj gamma
    have hx0 : x ≠ 0 := by
      intro hz
      exact gamma.ne_zero (hx.symm.trans (by rw [hz, map_zero]))
    obtain ⟨k, hk⟩ := hpowers x hx0
    refine Subgroup.mem_zpowers_iff.mpr ⟨-k, ?_⟩
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val]
    change (v w)⁻¹ ^ (-k) = _
    rw [inv_zpow, zpow_neg, inv_inv]
    exact hk.symm.trans hx
  have htop : valueGroup (.ofClass v) = ⊤ := by
    ext gamma
    simp only [Subgroup.mem_top, iff_true]
    apply mem_valueGroup
    exact hsurj gamma
  exact { exists_generator_lt_one' := ⟨valuationValuePoleGenerator v w hw,
    hgen.trans htop.symm, (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw⟩ }

variable [v.IsRankOneDiscrete]
local instance discreteRankOne : v.RankOne :=
  Valuation.IsRankOneDiscrete.rankOne v (by norm_num : (1 : NNReal) < 2)

def discreteRealValuation : Valuation L NNReal :=
  v.restrict.map (Valuation.RankOne.hom v) (Valuation.RankOne.strictMono v).monotone

theorem discreteRealValuation_isEquiv : v.IsEquiv (discreteRealValuation v) := by
  intro x y
  exact (v.isEquiv_restrict x y).trans (Valuation.RankOne.strictMono v).le_iff_le.symm

theorem discreteRealValuation_strict (x : L) : discreteRealValuation v x < 1 ↔ v x < 1 := by
  have h : Valuation.RankOne.hom v (v.restrict x) < 1 ↔ v.restrict x < 1 := by
    simpa only [map_one] using
      ((Valuation.RankOne.strictMono v).lt_iff_lt
        (a := v.restrict x) (b := 1))
  exact h.trans (Valuation.restrict_lt_one_iff v)

theorem discreteRealValuation_subring : (discreteRealValuation v).valuationSubring = v.valuationSubring :=
  ((Valuation.isEquiv_iff_valuationSubring v (discreteRealValuation v)).mp
    (discreteRealValuation_isEquiv v)).symm

end Ladic
