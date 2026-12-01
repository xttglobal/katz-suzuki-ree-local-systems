/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.Parameters
public import Ladic.ValuedLang
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

/-! # Positive coordinate correction for the Ree tower

All three perturbed tower coordinates are constructed in the original field.
The degree bound `2h < q-2` replaces the separate expanded-term estimates.
This is an elementary coordinate-stability argument.
-/

namespace Ree

theorem coordinate_error_degree_bound {n : ℕ} (hn : 1 ≤ n) :
    2 * h n < q n - 2 := by
  have := h_ge_three hn
  have := three_h_lt_q hn
  omega

variable {K Γ : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) [HenselianLocalRing v.valuationSubring]

/-- Forward construction in the same valued field; the displayed error bounds
are conclusions. -/
theorem tower_coordinate_change {n : ℕ} (hn : 1 ≤ n) (R U V S δ : K)
    (hR : R ^ q n - R = S) (hU : U ^ q n - U = R ^ h n * S)
    (hV : V ^ q n - V = R ^ (2 * h n) * S) (hS : 1 < v S)
    (hδ : v δ ≤ (v S ^ (q n - 2))⁻¹) :
    ∃ R' U' V' : K,
      R' ^ q n - R' = S + δ ∧
      U' ^ q n - U' = R' ^ h n * (S + δ) ∧
      V' ^ q n - V' = R' ^ (2 * h n) * (S + δ) ∧
      v (R' - R) = v δ ∧ v (U' - U) < 1 ∧ v (V' - V) < 1 := by
  have hc : 0 < q n - 2 := by have := q_ge_twentyseven hn; omega
  have hε : (v S ^ (q n - 2))⁻¹ < 1 :=
    (inv_lt_one₀ (pow_pos (zero_lt_one.trans hS) _)).mpr (one_lt_pow₀ hS hc.ne')
  obtain ⟨α, hα, hαpos, hαval⟩ := Ladic.valued_lang_exists v (q n) (q_gt_one n) δ
    (hδ.trans_lt hε)
  have hRval := Ladic.valuation_lang_root_le v (q n) (q_gt_one n) hR hS
  have hR'val : v (R + α) ≤ v S := v.map_add_le hRval (hαpos.le.trans hS.le)
  have hαbound : v ((R + α) - R) ≤ (v S ^ (q n - 2))⁻¹ := by
    simpa only [add_sub_cancel_left, hαval] using hδ
  have hδbound : v ((S + δ) - S) ≤ (v S ^ (q n - 2))⁻¹ := by
    simpa only [add_sub_cancel_left] using hδ
  have hb : v ((R + α) ^ h n * (S + δ) - R ^ h n * S) < 1 :=
    Ladic.valuation_monomial_difference_lt_one v (h n) (q n - 2)
      (by have := coordinate_error_degree_bound hn; omega)
      (R + α) R (S + δ) S (v S) hS hR'val hRval le_rfl hαbound hδbound
  have hd : v ((R + α) ^ (2 * h n) * (S + δ) - R ^ (2 * h n) * S) < 1 :=
    Ladic.valuation_monomial_difference_lt_one v (2 * h n) (q n - 2)
      (coordinate_error_degree_bound hn)
      (R + α) R (S + δ) S (v S) hS hR'val hRval le_rfl hαbound hδbound
  obtain ⟨β, hβ, hβpos, _⟩ := Ladic.valued_lang_exists v (q n) (q_gt_one n) _ hb
  obtain ⟨γ, hγ, hγpos, _⟩ := Ladic.valued_lang_exists v (q n) (q_gt_one n) _ hd
  have hadd (x y : K) : (x + y) ^ q n - (x + y) =
      (x ^ q n - x) + (y ^ q n - y) := by
    rw [q, add_pow_char_pow]
    ring
  refine ⟨R + α, U + β, V + γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hadd, hR, hα]
  · rw [hadd, hU, hβ]
    ring
  · rw [hadd, hV, hγ]
    ring
  · simpa only [add_sub_cancel_left] using hαval
  · simpa only [add_sub_cancel_left] using hβpos
  · simpa only [add_sub_cancel_left] using hγpos

end Ree
