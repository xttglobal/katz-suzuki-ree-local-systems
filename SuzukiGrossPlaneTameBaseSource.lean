/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.BorelExtension
import ReeLaurentPowerRigiditySource
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! The cyclic fixed field in the first Laurent line is exactly the
image of the degree q−1 power substitution. -/
noncomputable section
namespace Suzuki.GrossPlane
open Ree.RigidityLaurent IntermediateField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable (k : Type*) [Field k]

private theorem power_coeff_mul (m : ℕ) (hm : 0 < m) (x : LaurentSeries k) (j : ℤ) :
    (powerChart k m hm x).coeff (m*j) = x.coeff j :=
  HahnSeries.embDomain_coeff

private theorem power_coeff_off (m : ℕ) (hm : 0 < m) (x : LaurentSeries k) (j : ℤ)
    (hj : ¬(m : ℤ) ∣ j) : (powerChart k m hm x).coeff j = 0 := by
  apply HahnSeries.embDomain_notin_range
  rintro ⟨a,ha⟩
  exact hj ⟨a,ha.symm⟩

theorem power_series (m : ℕ) (hm : 0 < m) (f : PowerSeries k) :
    powerChart k m hm (seriesInclusion k f) =
      seriesInclusion k (PowerSeries.expand m hm.ne' f) := by
  ext j
  by_cases hd : (m : ℤ) ∣ j
  · obtain ⟨a,rfl⟩ := hd
    rw [power_coeff_mul]
    change (f : LaurentSeries k).coeff a = ((PowerSeries.expand m hm.ne' f : PowerSeries k) : LaurentSeries k).coeff (m*a)
    rw [PowerSeries.coeff_coe,PowerSeries.coeff_coe]
    by_cases ha : a < 0
    · simp [ha,mul_neg_of_pos_of_neg (by exact_mod_cast hm : 0 < (m : ℤ)) ha]
    · rw [if_neg ha,if_neg (not_lt.mpr (mul_nonneg (by positivity) (not_lt.mp ha))),
        Int.natAbs_mul,Int.natAbs_natCast,PowerSeries.coeff_expand_mul]
  · rw [power_coeff_off k m hm _ j hd]
    change _ = ((PowerSeries.expand m hm.ne' f : PowerSeries k) : LaurentSeries k).coeff j
    rw [PowerSeries.coeff_coe]
    split_ifs with hj
    · rfl
    · apply (PowerSeries.coeff_expand_of_not_dvd _ _ _ _).symm
      intro h
      apply hd
      have hh : (m:ℤ) ∣ (j.natAbs : ℤ) := by exact_mod_cast h
      simpa [Int.natCast_natAbs,abs_of_nonneg (not_lt.mp hj)] using hh

private theorem scaling_fixes_expand (m : ℕ) (hm : 0 < m) (u : k) (hu : u ^ m = 1)
    (f : PowerSeries k) : PowerSeries.rescale u (PowerSeries.expand m hm.ne' f) = PowerSeries.expand m hm.ne' f := by
  ext j
  rw [PowerSeries.coeff_rescale]
  by_cases hd : m ∣ j
  · obtain ⟨a,rfl⟩ := hd
    rw [pow_mul,hu,one_pow,one_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hd,mul_zero]

variable (n : ℕ) (c : SuzukiField n →+* k)
private theorem tamePositive : 0 < q n - 1 := by have := q_gt_one n; omega

def tamePowerEmbedding := powerChart k (q n - 1) (tamePositive n)

theorem tamePower_fixed (x : LaurentSeries k) :
    tamePowerEmbedding k n x ∈ tameFixedField k n c := by
  apply (tameFixedField_mem_iff k n c _).mpr
  intro η
  have hfix (f : PowerSeries k) :
      tameBase k n c η (tamePowerEmbedding k n (seriesInclusion k f)) =
        tamePowerEmbedding k n (seriesInclusion k f) := by
    rw [tamePowerEmbedding,power_series,tameBase,laurentScaling_series,scaling_fixes_expand k _ (tamePositive n)]
    change (c (↑η⁻¹ : SuzukiField n)) ^ (q n - 1) = 1
    rw [←map_pow,fixed_pow_q_sub_one n _ (Units.ne_zero _) (field_pow_q _ _),map_one]
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries k) x
  change tameBase k n c η (tamePowerEmbedding k n (seriesInclusion k a / seriesInclusion k b)) = _
  rw [map_div₀,map_div₀,hfix,hfix,map_div₀]
  rfl

theorem tamePower_range : (tamePowerEmbedding k n).fieldRange = tameFixedField k n c := by
  classical
  let S := (tamePowerEmbedding k n).fieldRange
  have inc : S ≤ tameFixedField k n c := by rintro _ ⟨x,rfl⟩; exact tamePower_fixed k n c x
  let b (i : Fin (q n - 1)) : LaurentSeries k := (parameter k) ^ i.val
  have hs : Submodule.span S (Set.range b) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,hy⟩ := powerChart_expansion k _ (tamePositive n) x
    rw [hy]
    apply Submodule.sum_mem
    intro j _
    let d : S := (tamePowerEmbedding k n).equivFieldRange (y j)
    have h : d • b j ∈ Submodule.span S (Set.range b) :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    exact (mul_comm _ _).trans (rfl : (d:LaurentSeries k) * b j = d • b j) ▸ h
  letI : Module.Finite S (LaurentSeries k) := ⟨hs ▸ (Submodule.fg_span (Set.finite_range b))⟩
  apply IntermediateField.eq_of_le_of_finrank_le' inc
  rw [show Module.finrank (tameFixedField k n c) (LaurentSeries k) = q n - 1 from tameBase_finrank k n c]
  simpa using (finrank_le_of_span_eq_top hs)

end Suzuki.GrossPlane
