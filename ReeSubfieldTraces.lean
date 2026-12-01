/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeTable

/-! Restriction of the original four-term polynomial to every subfield
of the defining field. The degree in the Gauss normalization is the
degree of the field on which the sum is evaluated. -/
noncomputable section
namespace Ree.DefiningField
open Finset Polynomial
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
  {n j : ℕ} (div : 2*j+1 ∣ 2*n+1) (card : Fintype.card K = q j)

include div in
private theorem index_decomposition : ∃ s, n = j + (2*j+1)*s := by
  obtain ⟨b,hb⟩ := div
  have odd : b % 2 = 1 := by
    have eq := congrArg (fun x : ℕ => x % 2) hb
    simpa [Nat.mul_mod, Nat.add_mod] using eq.symm
  refine ⟨b/2, ?_⟩
  have hb' : b = 2*(b/2)+1 := by omega
  nth_rw 1 [hb'] at hb
  nlinarith

include card in
private theorem iteratedPower (x : K) (m : ℕ) : x^((q j)^m) = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, ← card]
    exact FiniteField.pow_card x

include div card in
private theorem subfieldPowers (x : K) :
    x^(q n) = x ∧ x^(h n) = x^(h j) := by
  obtain ⟨s,hs⟩ := index_decomposition div
  obtain ⟨b,hb⟩ := div
  constructor
  · change x^(3^(2*n+1)) = x
    rw [hb, pow_mul]
    exact iteratedPower card x b
  · change x^(3^n) = x^(3^j)
    rw [hs, pow_add, pow_mul (3:ℕ) (2*j+1) s, Nat.mul_comm (3^j) _, pow_mul]
    rw [show x ^ ((3^(2*j+1))^s) = x from iteratedPower card x s]

include div card in
theorem katzPoly_subfield (x : K) (hx : x ≠ 0) : (katzPoly n).eval x = (katzPoly j).eval x := by
  have qpow (y : K) : y^(q n) = y^(q j) :=
    (subfieldPowers div card y).1.trans (card ▸ FiniteField.pow_card y).symm
  have hpow (y : K) (c : ℕ) : y^(c*h n) = y^(c*h j) := by
    rw [Nat.mul_comm c (h n), Nat.mul_comm c (h j), pow_mul, pow_mul, (subfieldPowers div card y).2]
  have epow : x^(e n) = x^(e j) := by
    apply mul_right_cancel₀ (pow_ne_zero (3*h n) hx)
    conv_rhs => rw [hpow x 3]
    rw [← pow_add, ← pow_add, e_add, e_add, pow_succ, pow_succ, qpow]
  have apow (y : K) : y^(a n) = y^(a j) := by
    simp only [a, pow_add, pow_one, qpow y, hpow y 3]
  simp only [katzPoly, phasePoly, eval_comp, eval_sub, eval_pow, eval_X, epow]
  rw [apow]
  simp only [pow_add, hpow]

include div card in
theorem katzSum_subfield (ψ : AddChar K ℂ) (t : K) : katzSum n ψ t = katzSum j ψ t := by
  unfold katzSum
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = 0
  · subst x
    simp [chi]
  · rw [katzPoly_subfield div card x hx]

variable [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]

def traceAtDegree (n d : ℕ) (φ : AddChar (ZMod 3) ℂ) (t : K) : ℂ :=
  -katzSum n (lifted φ) t / (beta φ)^d

include div card in
theorem normalizedTrace_subfield (φ : AddChar (ZMod 3) ℂ) (t : K) :
    traceAtDegree n (2*j+1) φ t = normalizedTrace j φ t := by
  unfold traceAtDegree normalizedTrace
  rw [katzSum_subfield div card]

include div card in
theorem subfield_table (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) :
    let T := traceAtDegree (K := K) n (2*j+1) φ
    let M := fun z : ℂ => (univ.filter fun x : K => T x = z).card
    8*M (-1)+1 = 3*q j ∧ 3*M 0 = q j ∧ 4*M 1 = q j+1 ∧ 24*M 3+3 = q j ∧
      ∀ t, T t ∈ ({-1,0,1,3} : Finset ℂ) := by
  simpa only [normalizedTrace_subfield div card, traceFrequency] using katz_ree_histogram j φ card hp

end Ree.DefiningField
