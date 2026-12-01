/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ExactCenterLiftPolynomial
import Ree.PhaseMonomialShiftBlocks
import Ladic.ValuationPolynomialScaledBlock

/- All nonconstant coefficients of the normalized derivative are
integral in the source centre coordinate, uniformly in n. -/
noncomputable section
namespace Ree
open Polynomial
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3]
  [LinearOrderedCommGroupWithZero G]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem exactCenterLiftPolynomial_increment_formula {n : ℕ} (hn : 1 ≤ n)
    (s zeta w : K) (hs : s ≠ 0) :
    exactCenterLiftPolynomial n s zeta w -
      C ((exactCenterLiftPolynomial n s zeta w).coeff 0) =
    C (s ^ q n) * ((C w + C (zeta / s) * X) ^ (D n - 1) - C w ^ (D n - 1)) +
      C s * ((C w + C (zeta / s) * X) ^ (m n - 1) - C w ^ (m n - 1)) -
      C (1 / s ^ h n) *
        ((C w + C (zeta / s) * X) ^ (l n - 1) - C w ^ (l n - 1)) -
      C (1 / s ^ (3 * h n)) *
        ((C w + C (zeta / s) * X) ^ (e n - 1) - C w ^ (e n - 1)) := by
  have ha : 1 / s ^ (3 * h n + 1) * s ^ a n = s ^ q n := by
    rw [a, show q n + 3 * h n + 1 = q n + (3 * h n + 1) by omega, pow_add]
    field_simp [hs] <;> simp only [pow_add, pow_one] <;> ring
  have hm : 1 / s ^ (3 * h n + 1) * s ^ (3 * h n + 2) = s := by
    rw [show 3 * h n + 2 = (3 * h n + 1) + 1 by omega, pow_succ]
    field_simp [hs] <;> simp only [pow_add, pow_one] <;> ring
  have hl : 1 / s ^ (3 * h n + 1) * s ^ (2 * h n + 1) = 1 / s ^ h n := by
    rw [show 3 * h n + 1 = (2 * h n + 1) + h n by omega, pow_add]
    field_simp [hs]
  have he : 1 / s ^ (3 * h n + 1) * s = 1 / s ^ (3 * h n) := by
    rw [pow_succ]
    field_simp [hs]
  rw [exactCenterLiftPolynomial_coeff_zero, exactCenterLiftPolynomial,
    derivative_descentPhase hn]
  simp only [add_comp, sub_comp, mul_comp, C_comp, pow_comp, X_comp, one_comp,
    eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one,
    div_eq_mul_inv, map_add, map_sub, map_mul, map_pow, map_one]
  have hL : C (zeta / s) * X + C w = C w + C (zeta / s) * X := add_comm _ _
  simp only [div_eq_mul_inv, map_mul] at hL
  rw [hL]
  have hca := congrArg (C : K →+* K[X]) ha
  have hcm := congrArg (C : K →+* K[X]) hm
  have hcl := congrArg (C : K →+* K[X]) hl
  have hce := congrArg (C : K →+* K[X]) he
  simp only [div_eq_mul_inv, map_mul, map_pow, map_one, one_mul] at hca hcm hcl hce
  linear_combination hca *
      ((C w + C zeta * C (s⁻¹) * X) ^ (D n - 1) - C w ^ (D n - 1)) +
    hcm * ((C w + C zeta * C (s⁻¹) * X) ^ (m n - 1) - C w ^ (m n - 1)) -
    hcl * ((C w + C zeta * C (s⁻¹) * X) ^ (l n - 1) - C w ^ (l n - 1)) -
    hce * ((C w + C zeta * C (s⁻¹) * X) ^ (e n - 1) - C w ^ (e n - 1))

theorem exactCenterLiftPolynomial_increment_integral {n : ℕ} (hn : 1 ≤ n)
    (v : Valuation K G) (s zeta w : K) (hs : s ≠ 0)
    (hsv : 1 ≤ v s) (hz : v zeta ≤ 1) (hw : v w ≤ 1) :
    exactCenterLiftPolynomial n s zeta w -
      C ((exactCenterLiftPolynomial n s zeta w).coeff 0) ∈
        Ladic.valuationPolynomialRing v := by
  let O := Ladic.valuationPolynomialRing v
  let d := zeta / s
  let L : K[X] := C w + C d * X
  have hd : v d ≤ 1 := by
    dsimp [d]
    rw [map_div₀]
    exact div_le_one_of_le₀ (hz.trans hsv) zero_le
  have hsd : v (s * d) ≤ 1 := by
    have he : s * d = zeta := by dsimp [d]; field_simp [hs]
    rwa [he]
  have hsp (k : ℕ) (hk : 0 < k) : v (s * d ^ k) ≤ 1 := by
    have he : s * d ^ k = (s * d) * d ^ (k - 1) := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
    rw [he, map_mul, map_pow]
    exact (mul_le_mul' hsd (pow_le_one₀ zero_le hd)).trans (by simp)
  have hwC : C w ∈ O := Ladic.valuationPolynomialRing_C v w hw
  have hdC : C d ∈ O := Ladic.valuationPolynomialRing_C v d hd
  have hX : (X : K[X]) ∈ O := Ladic.valuationPolynomialRing_X v
  have hL : L ∈ O := O.add_mem hwC (O.mul_mem hdC hX)
  have hfq : L ^ q n = C (w ^ q n) + C (d ^ q n) * X ^ q n := by
    dsimp [L]
    simp only [q, add_pow_char_pow, mul_pow, ← map_pow]
  have hf3 : L ^ (3 * h n) = C (w ^ (3 * h n)) + C (d ^ (3 * h n)) * X ^ (3 * h n) := by
    rw [add_pow_three_h]
    simp only [L, mul_pow, ← map_pow]
  have hD : C (s ^ q n) * (L ^ (D n - 1) - C w ^ (D n - 1)) ∈ O := by
    rw [D_sub_one, Nat.add_sub_cancel, pow_mul, hfq, pow_mul, ← map_pow]
    apply Ladic.valuationPolynomialRing_scaledBlock v (w ^ q n) (d ^ q n)
      (s ^ q n) (q n - 1) (q n)
    · rw [map_pow]; exact pow_le_one₀ zero_le hw
    · rw [map_pow]; exact pow_le_one₀ zero_le hd
    · rw [← mul_pow, map_pow]; exact pow_le_one₀ zero_le hsd
  let N := q n - h n - 1
  let B : K[X] := C (w ^ (3 * h n)) + C (d ^ (3 * h n)) * X ^ (3 * h n)
  have hB : B ∈ O := by
    change (C (w ^ (3 * h n)) + C (d ^ (3 * h n)) * X ^ (3 * h n)) ∈ O
    rw [← hf3]
    exact O.pow_mem hL _
  have hmexp : m n - 1 = 3 * h n * N + 1 := by
    dsimp [N]
    rw [m_cubic_block_exponent]
    omega
  have hM : C s * (L ^ (m n - 1) - C w ^ (m n - 1)) ∈ O := by
    have he : C s * (L ^ (m n - 1) - C w ^ (m n - 1)) =
        C (s * d) * X * B ^ N +
          C (s * w) * (B ^ N - (C (w ^ (3 * h n))) ^ N) := by
      rw [hmexp, pow_succ', pow_mul, hf3, pow_succ', pow_mul]
      dsimp [L, B]
      simp only [map_mul, map_pow]
      ring
    rw [he]
    apply O.add_mem
    · exact O.mul_mem (O.mul_mem (Ladic.valuationPolynomialRing_C v (s * d) hsd) hX)
        (O.pow_mem hB N)
    · apply Ladic.valuationPolynomialRing_scaledBlock v (w ^ (3 * h n))
        (d ^ (3 * h n)) (s * w) N (3 * h n)
      · rw [map_pow]; exact pow_le_one₀ zero_le hw
      · rw [map_pow]; exact pow_le_one₀ zero_le hd
      · rw [mul_right_comm, map_mul]
        exact (mul_le_mul' (hsp _ (Nat.mul_pos (by decide) (h_pos n))) hw).trans (by simp)
  have hsmall (k : ℕ) : v (1 / s ^ k) ≤ 1 := by
    rw [map_div₀, map_one, map_pow, one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hsv)
  have hrest (k j : ℕ) : C (1 / s ^ k) * (L ^ j - C w ^ j) ∈ O :=
    O.mul_mem (Ladic.valuationPolynomialRing_C v _ (hsmall k))
      (O.sub_mem (O.pow_mem hL j) (O.pow_mem hwC j))
  rw [exactCenterLiftPolynomial_increment_formula hn s zeta w hs]
  exact O.sub_mem (O.sub_mem (O.add_mem hD hM) (hrest (h n) (l n - 1)))
    (hrest (3 * h n) (e n - 1))

end Ree
