/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentTowerValuation
public import Ree.TowerAuxiliaryEquations

@[expose] public section

/-! Exact intrinsic values of the first three Ree auxiliary functions.
The ratio of the first two supplies a further q-th root in the value group.
It is not yet asserted to be a uniformizer of the full extension. -/

namespace Ree.LaurentTower

open CoordinateChange

noncomputable abbrev auxiliary₁ (n : ℕ) := CoordinateChange.auxiliary₁ n (coordinates n)
noncomputable abbrev auxiliary₂ (n : ℕ) := CoordinateChange.auxiliary₂ n (coordinates n)
noncomputable abbrev auxiliary₃ (n : ℕ) := CoordinateChange.auxiliary₃ n (coordinates n)

private theorem lang_value {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (n : ℕ) (x t : K) (he : lang n x = t) (ht : 1 < v t) :
    1 < v x ∧ v x ^ q n = v t := by
  have hx : 1 < v x := by
    by_contra! hh
    have hle : v (lang n x) ≤ 1 :=
      v.map_sub_le (by rw [map_pow]; exact pow_le_one₀ zero_le hh) hh
    rw [he] at hle
    exact not_le_of_gt ht hle
  refine ⟨hx, ?_⟩
  rw [← he, lang, v.map_sub_eq_of_lt_left, map_pow]
  rw [map_pow]
  exact lt_self_pow₀ hx (q_gt_one n)

theorem auxiliary₁_value (n : ℕ) : 1 < valuation n (auxiliary₁ n) ∧
    valuation n (auxiliary₁ n) ^ q n = valuation n (coordinates n).R ^ (q n + 3 * h n) := by
  have hp : valuation n ((coordinates n).R ^ (3 * h n) * pole n) =
      valuation n (coordinates n).R ^ (q n + 3 * h n) := by
    rw [map_mul, map_pow, ← (R_value n).2, ← pow_add]
    exact congrArg (fun d : ℕ => valuation n (coordinates n).R ^ d) (Nat.add_comm _ _)
  have hv := lang_value (valuation n) n _ _
    (CoordinateChange.auxiliary₁_equation n (pole n) (coordinates n) (equations n))
    (by rw [hp]; exact one_lt_pow₀ (R_value n).1 (by have := q_pos n; omega))
  exact ⟨hv.1, hv.2.trans hp⟩

private theorem powered_product (n d : ℕ) (b : Extension n)
    (hb : 1 < valuation n b) (hbq : valuation n b ^ q n = valuation n (coordinates n).R ^ (q n + d * h n)) :
    1 < valuation n (b ^ (3 * h n) * pole n) ∧
    valuation n (b ^ (3 * h n) * pole n) =
      valuation n (coordinates n).R ^ (q n + 3 * h n + d) := by
  have hp : 1 < valuation n (b ^ (3 * h n) * pole n) := by
    rw [map_mul, map_pow]
    exact one_lt_mul_of_lt_of_le
      (one_lt_pow₀ hb (by have := h_pos n; omega)) (pole_value n).1.le
  refine ⟨hp, ?_⟩
  apply (pow_left_inj₀ zero_le zero_le (q_pos n).ne').mp
  rw [map_mul, map_pow, mul_pow, pow_right_comm, hbq, ← (R_value n).2]
  simp only [← pow_mul, ← pow_add]
  apply congrArg (fun d : ℕ => valuation n (coordinates n).R ^ d)
  rw [q_eq]
  ring

theorem auxiliary₂_value (n : ℕ) : 1 < valuation n (auxiliary₂ n) ∧
    valuation n (auxiliary₂ n) ^ q n = valuation n (coordinates n).R ^ (q n + 3 * h n + 1) := by
  have hp := powered_product n 1 (coordinates n).U (U_value n).1
    (by simpa only [one_mul] using (U_value n).2)
  have hv := lang_value (valuation n) n _ _
    (CoordinateChange.auxiliary₂_equation n (pole n) (coordinates n) (equations n)) hp.1
  exact ⟨hv.1, hv.2.trans hp.2⟩

theorem auxiliary₃_value (n : ℕ) : 1 < valuation n (auxiliary₃ n) ∧
    valuation n (auxiliary₃ n) ^ q n = valuation n (coordinates n).R ^ (q n + 3 * h n + 2) := by
  have hp := powered_product n 2 (coordinates n).V (V_value n).1 (V_value n).2
  have hv := lang_value (valuation n) n _ _
    (CoordinateChange.auxiliary₃_equation n (pole n) (coordinates n) (equations n)) hp.1
  exact ⟨hv.1, hv.2.trans hp.2⟩

noncomputable def auxiliaryRatio (n : ℕ) : Extension n := auxiliary₁ n / auxiliary₂ n

theorem auxiliaryRatio_value_pow (n : ℕ) :
    valuation n (auxiliaryRatio n) ^ q n = (valuation n (coordinates n).R)⁻¹ := by
  rw [auxiliaryRatio, map_div₀, div_pow, (auxiliary₁_value n).2, (auxiliary₂_value n).2,
    pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans
      (R_value n).1))), one_div]

theorem auxiliaryRatio_value_lt_one (n : ℕ) : valuation n (auxiliaryRatio n) < 1 := by
  by_contra! hh
  have hp := one_le_pow₀ hh (n := q n)
  rw [auxiliaryRatio_value_pow] at hp
  exact not_le_of_gt ((inv_lt_one₀ (zero_lt_one.trans (R_value n).1)).mpr (R_value n).1) hp

end Ree.LaurentTower
