/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseBinomialBlocks
import Ladic.ValuationCharThreeBinomial
import Mathlib.Tactic

/- Uniform bounds for the four discarded phase binomial tails. -/
noncomputable section
namespace Ree
set_option autoImplicit false
variable {K G : Type*} [CommRing K] [CharP K 3]
  [LinearOrderedCommMonoidWithZero G]

def phaseDTruncation (n : ℕ) (t : K) : K := (1 + t) * (1 - t ^ q n)
def phaseMTruncation (n : ℕ) (t : K) : K := (1 + t) ^ 2 * (1 - t ^ (3 * h n))
def phaseLTruncation (n : ℕ) (t : K) : K :=
  (1 + t) * (1 - t ^ h n + (t ^ h n) ^ 2)
def phaseETruncation (t : K) : K := 1 + t

theorem phase_D_tail_bound (v : Valuation K G) (n : ℕ) (t : K) (ht : v t ≤ 1) :
    v ((1 + t) ^ D n - phaseDTruncation n t) ≤ v t ^ (2 * q n) := by
  rw [phase_D_binomial_block, phaseDTruncation, ← mul_sub, map_mul]
  have hb := Ladic.valuation_charThree_linear_remainder_le v (q n - 1) (t ^ q n)
    (q_sub_one_mod_three n) (by rw [map_pow]; exact pow_le_one₀ zero_le ht)
  rw [v.map_pow, ← pow_mul, Nat.mul_comm (q n) 2] at hb
  calc
    _ ≤ 1 * v t ^ (2 * q n) := mul_le_mul' (v.map_add_le (by simp) ht) hb
    _ = _ := one_mul _

theorem phase_m_tail_bound (v : Valuation K G) {n : ℕ} (hn : 1 ≤ n)
    (t : K) (ht : v t ≤ 1) :
    v ((1 + t) ^ m n - phaseMTruncation n t) ≤ v t ^ (6 * h n) := by
  rw [phase_m_binomial_block, phaseMTruncation, ← mul_sub, map_mul, map_pow]
  have hb := Ladic.valuation_charThree_linear_remainder_le v (q n - h n - 1)
    (t ^ (3 * h n)) (m_block_mod_three hn)
    (by rw [map_pow]; exact pow_le_one₀ zero_le ht)
  rw [v.map_pow, ← pow_mul, show (3 * h n) * 2 = 6 * h n by omega] at hb
  calc
    _ ≤ 1 * v t ^ (6 * h n) := mul_le_mul'
      (pow_le_one₀ zero_le (v.map_add_le (by simp) ht)) hb
    _ = _ := one_mul _

theorem phase_l_tail_bound (v : Valuation K G) (n : ℕ) (t : K) (ht : v t ≤ 1) :
    v ((1 + t) ^ l n - phaseLTruncation n t) ≤ v t ^ (3 * h n) := by
  rw [phase_l_binomial_block, phaseLTruncation, ← mul_sub, map_mul]
  have hb := Ladic.valuation_charThree_quadratic_remainder_le v (2 * q n - 3 * h n - 1)
    (t ^ h n) (l_block_mod_three n)
    (by rw [map_pow]; exact pow_le_one₀ zero_le ht)
  rw [v.map_pow, ← pow_mul (v t) (h n) 3, Nat.mul_comm (h n) 3] at hb
  calc
    _ ≤ 1 * v t ^ (3 * h n) := mul_le_mul' (v.map_add_le (by simp) ht) hb
    _ = _ := one_mul _

theorem phase_e_tail_bound (v : Valuation K G) (n : ℕ) (t : K) (ht : v t ≤ 1) :
    v ((1 + t) ^ e n - phaseETruncation t) ≤ v t ^ (3 * h n) := by
  have he : (1 + t) ^ e n - phaseETruncation t =
      (1 + t) * ((1 + t ^ (3 * h n)) ^ (h n - 1) - 1) := by
    rw [phase_e_binomial_block, phaseETruncation]
    ring
  rw [he, map_mul]
  have hb := Ladic.valuation_one_add_pow_sub_one_le v (h n - 1) (t ^ (3 * h n))
    (by rw [map_pow]; exact pow_le_one₀ zero_le ht)
  rw [v.map_pow] at hb
  calc
    _ ≤ 1 * v t ^ (3 * h n) := mul_le_mul' (v.map_add_le (by simp) ht) hb
    _ = _ := one_mul _

end Ree
