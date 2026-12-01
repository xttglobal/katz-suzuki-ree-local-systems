/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeTable
import Mathlib.Algebra.Order.Round

/-! Rounding Lübeck's six group proportions in Katz, §6, after
multiplication by the size of the defining field. The last row has
the identity trace q²−q+1, as in Katz's correction. -/
noncomputable section
namespace Ree.DefiningField
open Finset

def luebeckProportion (Q : ℚ) : Fin 6 → ℚ :=
  ![1/Q^3, 3/8, Q*(Q-2)/(3*(Q^2-Q+1)), (Q^3+Q^2-4)/(4*Q^2*(Q-1)),
    (Q-3)/(24*(Q+1)), 1/(Q^3*(Q^3+1)*(Q-1))]

def luebeckTraceValue (n : ℕ) : Fin 6 → ℂ := ![1-(q n : ℂ), -1, 0, 1, 3, (D n : ℂ)]

private theorem round_offset (m : ℤ) (a δ : ℚ) (eq : a = m + δ)
    (lo : -1/2 < δ) (hi : δ < 1/2) : round a = m := by
  apply round_eq_iff.mpr
  constructor <;> linarith

private theorem rounded_six (Q : ℚ) (hQ : 27 ≤ Q) (A B C E : ℤ)
    (ha : 8*(A:ℚ)+1 = 3*Q) (hb : 3*(B:ℚ) = Q)
    (hc : 4*(C:ℚ) = Q+1) (he : 24*(E:ℚ)+3 = Q) :
    ∀ i : Fin 6, round (Q * luebeckProportion Q i) = ![0,A,B,C,E,0] i := by
  have x : 0 < Q := by linarith
  have u : 0 < Q-1 := by linarith
  have v : 0 < Q^2-Q+1 := by nlinarith [sq_nonneg (Q-1)]
  have w : 0 < Q^3+1 := by positivity
  have xx : 2 < Q^2 := by nlinarith [sq_nonneg (Q-2)]
  have qq : 0 < Q^2-5*Q := by nlinarith [mul_pos x (show 0<Q-5 by linarith)]
  have large : 2 < Q^2*(Q^3+1)*(Q-1) := by
    apply xx.trans_le
    calc Q^2 ≤ Q^2*(Q^3+1) := le_mul_of_one_le_right (by positivity) (by nlinarith [pow_pos x 3])
         _ ≤ Q^2*(Q^3+1)*(Q-1) := le_mul_of_one_le_right (by positivity) (by linarith)
  intro i
  fin_cases i
  · change round (Q * (1/Q^3)) = 0
    apply round_offset 0 _ (1/Q^2)
    · push_cast; field_simp; ring
    · have : 0 < 1/Q^2 := by positivity
      linarith
    · apply (div_lt_iff₀ (by positivity : 0 < Q^2)).mpr
      linarith
  · change round (Q * (3/8)) = A
    apply round_offset A _ (1/8) <;> linarith
  · change round (Q * (Q*(Q-2)/(3*(Q^2-Q+1)))) = B
    apply round_offset B _ (-(Q*(Q+1))/(3*(Q^2-Q+1)))
    · have b : (B:ℚ) = Q/3 := by linarith
      rw [b]; field_simp; ring
    · apply (lt_div_iff₀ (by positivity : 0 < 3*(Q^2-Q+1))).mpr
      nlinarith
    · have h : -(Q*(Q+1))/(3*(Q^2-Q+1)) < 0 := div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
  · change round (Q * ((Q^3+Q^2-4)/(4*Q^2*(Q-1)))) = C
    apply round_offset C _ ((Q^2+Q-4)/(4*Q*(Q-1)))
    · have c : (C:ℚ) = (Q+1)/4 := by linarith
      rw [c]; field_simp; ring
    · have h : 0 < (Q^2+Q-4)/(4*Q*(Q-1)) := div_pos (by nlinarith) (by positivity)
      linarith
    · apply (div_lt_iff₀ (by positivity : 0 < 4*Q*(Q-1))).mpr
      nlinarith
  · change round (Q * ((Q-3)/(24*(Q+1)))) = E
    apply round_offset E _ (-(Q-3)/(24*(Q+1)))
    · have e : (E:ℚ) = (Q-3)/24 := by linarith
      rw [e]; field_simp; ring
    · apply (lt_div_iff₀ (by positivity : 0 < 24*(Q+1))).mpr
      linarith
    · have h : -(Q-3)/(24*(Q+1)) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
  · change round (Q * (1/(Q^3*(Q^3+1)*(Q-1)))) = 0
    apply round_offset 0 _ (1/(Q^2*(Q^3+1)*(Q-1)))
    · push_cast; field_simp; ring
    · have h : 0 < 1/(Q^2*(Q^3+1)*(Q-1)) := by positivity
      linarith
    · apply (div_lt_iff₀ (by positivity : 0 < Q^2*(Q^3+1)*(Q-1))).mpr
      linarith

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
  [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]

theorem rounded_definingField_traceFrequency (n : ℕ) (hn : 1 ≤ n) (card : Fintype.card K = q n)
    (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) (i : Fin 6) :
    round ((q n : ℚ) * luebeckProportion (q n) i) = (traceFrequency (K := K) n φ (luebeckTraceValue n i) : ℤ) := by
  classical
  let M := traceFrequency (K := K) n φ
  obtain ⟨ha,hb,hc,he,support⟩ := katz_ree_histogram n φ card hp
  have hq := q_ge_twentyseven hn
  have hd : 3 < D n := by
    rw [D_sub_one]
    have h := Nat.mul_le_mul (by omega : 2 ≤ q n) (by omega : 2 ≤ q n-1)
    omega
  have outside (z : ℂ) (hz : z ∉ ({-1,0,1,3} : Finset ℂ)) : M z = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact hz ((Finset.mem_filter.mp ht).2 ▸ support t)
  have hz : M (1-(q n : ℂ)) = 0 := by
    apply outside
    have g : (27:ℝ) ≤ q n := by exact_mod_cast hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h|h|h|h) <;> apply_fun Complex.re at h <;> norm_num at h <;> linarith
  have hi : M (D n : ℂ) = 0 := by
    apply outside
    have g : (3:ℝ) < D n := by exact_mod_cast hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h|h|h|h) <;> apply_fun Complex.re at h <;> norm_num at h <;> linarith
  have h := rounded_six (q n) (by exact_mod_cast hq) (M (-1)) (M 0) (M 1) (M 3)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast he) i
  rw [h]
  change ![0,(M (-1) : ℤ),(M 0 : ℤ),(M 1 : ℤ),(M 3 : ℤ),0] i = (M (luebeckTraceValue n i) : ℤ)
  fin_cases i <;> simp [luebeckTraceValue, hz, hi]

end Ree.DefiningField
