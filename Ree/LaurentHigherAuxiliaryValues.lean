/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentAuxiliaryValues
public import Ree.TowerHigherAuxiliaries
public import Ladic.ValuationLangPowers

@[expose] public section

/-! Higher auxiliary pole values, derived from the corrected equations. They
are identities in the intrinsic value group, without a degree or ramification
hypothesis. The exponents agree with Table 14 of Eid–Duursma. -/

namespace Ree.LaurentTower

noncomputable abbrev auxiliary₄ (n : ℕ) := CoordinateChange.auxiliary₄ n (coordinates n)
noncomputable abbrev auxiliary₆ (n : ℕ) := CoordinateChange.auxiliary₆ n (coordinates n)
noncomputable abbrev auxiliary₇ (n : ℕ) := CoordinateChange.auxiliary₇ n (coordinates n)
noncomputable abbrev auxiliary₈ (n : ℕ) := CoordinateChange.auxiliary₈ n (coordinates n)

private theorem product₁_value (n : ℕ) :
    valuation n ((coordinates n).R * auxiliary₁ n) ^ q n =
      valuation n (coordinates n).R ^ (2 * q n + 3 * h n) := by
  rw [map_mul, mul_pow, (auxiliary₁_value n).2, ← pow_add]
  congr 1
  omega

private theorem product₂_value (n : ℕ) :
    valuation n ((coordinates n).R * auxiliary₂ n) ^ q n =
      valuation n (coordinates n).R ^ (2 * q n + 3 * h n + 1) := by
  rw [map_mul, mul_pow, (auxiliary₂_value n).2, ← pow_add]
  congr 1
  omega

theorem auxiliary₄_value (n : ℕ) : 1 < valuation n (auxiliary₄ n) ∧
    valuation n (auxiliary₄ n) ^ q n = valuation n (coordinates n).R ^ (q n + 2 * h n + 1) := by
  have hlt : valuation n (auxiliary₂ n) < valuation n ((coordinates n).R * auxiliary₁ n) := by
    apply (pow_lt_pow_iff_left₀ zero_le zero_le (q_pos n).ne').mp
    rw [(auxiliary₂_value n).2, product₁_value]
    exact pow_lt_pow_right₀ (R_value n).1 (by have := q_gt_one n; omega)
  have hd := (valuation n).map_sub_eq_of_lt_right hlt
  have hda : 1 < valuation n (auxiliary₂ n - (coordinates n).R * auxiliary₁ n) := by
    rw [hd]
    exact (auxiliary₂_value n).1.trans hlt
  have hde : valuation n (auxiliary₂ n - (coordinates n).R * auxiliary₁ n) ^ q n =
      valuation n (coordinates n).R ^ (2 * q n + 3 * h n) := by rw [hd, product₁_value]
  have hv := Ladic.valuation_lang_monomial (valuation n) (q n) (h n) (q n)
    (2 * q n + 3 * h n) (q_gt_one n) (h_pos n) (auxiliary₄ n)
    (auxiliary₂ n - (coordinates n).R * auxiliary₁ n) (pole n) (coordinates n).R
    (CoordinateChange.auxiliary₄_equation n (pole n) (coordinates n) (equations n))
    hda (R_value n).1 hde (R_value n).2.symm
  refine ⟨hv.1, ?_⟩
  apply (pow_left_inj₀ zero_le zero_le (q_pos n).ne').mp
  rw [← pow_mul, hv.2, ← pow_mul]
  apply congrArg (fun d : ℕ => valuation n (coordinates n).R ^ d)
  rw [q_eq]
  ring

theorem auxiliary₇_value (n : ℕ) : 1 < valuation n (auxiliary₇ n) ∧
    valuation n (auxiliary₇ n) ^ (q n ^ 2) =
      valuation n (coordinates n).R ^ (q n ^ 2 + 2 * h n * q n + q n + h n) := by
  have hlt : valuation n (auxiliary₃ n) < valuation n ((coordinates n).R * auxiliary₂ n) := by
    apply (pow_lt_pow_iff_left₀ zero_le zero_le (q_pos n).ne').mp
    rw [(auxiliary₃_value n).2, product₂_value]
    exact pow_lt_pow_right₀ (R_value n).1 (by have := q_gt_one n; omega)
  have hd := (valuation n).map_sub_eq_of_lt_left hlt
  have hda : 1 < valuation n ((coordinates n).R * auxiliary₂ n - auxiliary₃ n) := by
    rw [hd]
    exact (auxiliary₃_value n).1.trans hlt
  have hde : valuation n ((coordinates n).R * auxiliary₂ n - auxiliary₃ n) ^ q n =
      valuation n (coordinates n).R ^ (2 * q n + 3 * h n + 1) := by rw [hd, product₂_value]
  have hv := Ladic.valuation_lang_monomial (valuation n) (q n) (h n) (q n)
    (2 * q n + 3 * h n + 1) (q_gt_one n) (h_pos n) (auxiliary₇ n)
    ((coordinates n).R * auxiliary₂ n - auxiliary₃ n) (pole n) (coordinates n).R
    (CoordinateChange.auxiliary₇_equation n (pole n) (coordinates n) (equations n))
    hda (R_value n).1 hde (R_value n).2.symm
  refine ⟨hv.1, ?_⟩
  rw [pow_two, hv.2]
  apply congrArg (fun d : ℕ => valuation n (coordinates n).R ^ d)
  rw [q_eq]
  ring

theorem auxiliary₆_value (n : ℕ) : 1 < valuation n (auxiliary₆ n) ∧
    valuation n (auxiliary₆ n) ^ (q n ^ 2) =
      valuation n (coordinates n).R ^ (q n ^ 2 + 3 * h n * q n + 2 * q n + 3 * h n) := by
  have hv := Ladic.valuation_lang_monomial (valuation n) (q n) (3 * h n) (q n)
    (q n + 2 * h n + 1) (q_gt_one n) (by have := h_pos n; omega) (auxiliary₆ n)
    (auxiliary₄ n) (pole n) (coordinates n).R
    (CoordinateChange.auxiliary₆_equation n (pole n) (coordinates n) (equations n))
    (auxiliary₄_value n).1 (R_value n).1 (auxiliary₄_value n).2 (R_value n).2.symm
  refine ⟨hv.1, ?_⟩
  rw [pow_two, hv.2]
  apply congrArg (fun d : ℕ => valuation n (coordinates n).R ^ d)
  rw [q_eq]
  ring

theorem auxiliary₈_value (n : ℕ) : 1 < valuation n (auxiliary₈ n) ∧
    valuation n (auxiliary₈ n) ^ (q n ^ 2) =
      valuation n (coordinates n).R ^ (q n ^ 2 + 3 * h n * q n + 2 * q n + 3 * h n + 1) := by
  have hv := Ladic.valuation_lang_monomial (valuation n) (q n) (3 * h n) (q n ^ 2)
    (q n ^ 2 + 2 * h n * q n + q n + h n) (q_gt_one n) (by have := h_pos n; omega)
    (auxiliary₈ n) (auxiliary₇ n) (pole n) (coordinates n).R
    (CoordinateChange.auxiliary₈_equation n (pole n) (coordinates n) (equations n))
    (auxiliary₇_value n).1 (R_value n).1 (auxiliary₇_value n).2 (R_value n).2.symm
  refine ⟨hv.1, ?_⟩
  apply (pow_left_inj₀ zero_le zero_le (q_pos n).ne').mp
  rw [← pow_mul, Nat.mul_comm (q n ^ 2) (q n), hv.2, ← pow_mul]
  apply congrArg (fun d : ℕ => valuation n (coordinates n).R ^ d)
  rw [q_eq]
  ring

end Ree.LaurentTower
