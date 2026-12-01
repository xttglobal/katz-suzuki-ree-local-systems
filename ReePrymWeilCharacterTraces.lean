/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilCharacterSums
import Mathlib.FieldTheory.Finite.Extension

/-! Both nontrivial cubic-character contributions over the s-th
extension are controlled by the original Katz coefficient sum. Their
ratio is χ_k(−1)^s, including at a vanishing Fourier parameter. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Ladic Module Finset Polynomial Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ

def coefficientAddChar : AddChar (ZMod 3) T where
  toFun := definingAdditiveValue ℓ
  map_zero_eq_one' := by
    change ((primeCoefficientCharacter 3 ℓ (Multiplicative.ofAdd (-(0 : ZMod 3))) : Tˣ) : T) = 1
    rw [neg_zero,show Multiplicative.ofAdd (0 : ZMod 3) = 1 from rfl,map_one,Units.val_one]
  map_add_eq_mul' a b := by
    change ((primeCoefficientCharacter 3 ℓ (Multiplicative.ofAdd (-(a+b))) : Tˣ) : T) = _
    rw [neg_add,show Multiplicative.ofAdd (-a + -b) = Multiplicative.ofAdd (-a)*Multiplicative.ofAdd (-b) from rfl,map_mul]
    rfl

theorem coefficientAddChar_nonzero : coefficientAddChar ℓ ≠ 0 := by
  intro h
  have atOne := DFunLike.congr_fun h 1
  have bad : primeCoefficientCharacter 3 ℓ (Multiplicative.ofAdd (-(1 : ZMod 3))) = 1 := Units.ext atOne
  exact primeCoefficientCharacter_ne_one 3 ℓ (by decide) bad

variable {k : Type} [Field k] [CharP k 3] [Fintype k]
variable [DecidableEq k] [Algebra (ZMod 3) k]

theorem coefficientAddChar_sum (n : ℕ) (t : k) :
    cubicCharacterSum (coefficientAddChar ℓ) n t = definingCoefficientSum ℓ n t := by
  unfold cubicCharacterSum definingCoefficientSum
  apply sum_congr rfl
  intro z _
  change _ = _ * definingAdditiveValue ℓ (Algebra.trace (ZMod 3) k ((katzPoly n).eval z + t*z))
  simp only [prymPhase,eval_add,eval_mul,eval_C,eval_X]
  rfl

theorem coefficient_projective_count (n : ℕ) (t : k) :
    let f := prymPhase n t
    (Nat.card (compactPoints k (f.comp (X^2))) : T) - Nat.card (compactPoints k f) =
      (1+((quadraticChar k (-1) : ℤ) : T))*definingCoefficientSum ℓ n t := by
  have h := cubicCharacterSum_projective (coefficientAddChar ℓ) (coefficientAddChar_nonzero ℓ) n t
  simpa only [coefficientAddChar_sum] using h

omit [Algebra (ZMod 3) k] in
theorem quadraticMinusOne_characteristicThree (n m : ℕ) (card : Fintype.card k = q n^m) :
    quadraticChar k (-1) = (-1 : ℤ)^m := by
  have r : ringChar k ≠ 2 := by rw [ringChar.eq k 3]; decide
  have χ : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rw [quadraticChar_neg_one r,card,q,Nat.cast_pow,Nat.cast_pow,map_pow,map_pow,Nat.cast_ofNat,χ,(show Odd (2*n+1) from ⟨n,rfl⟩).neg_one_pow]

omit [Algebra (ZMod 3) k] in
theorem coefficient_extension_point_difference (n m : ℕ) (card : Fintype.card k = q n^m) (s : ℕ) [NeZero s] (t : k) :
    let K := FiniteField.Extension k 3 s
    letI : Fintype K := Fintype.ofFinite _
    letI : DecidableEq K := Classical.decEq _
    let f := prymPhase n t
    (Nat.card (relativeCompactPoints k K (f.comp (X^2))) : T) - Nat.card (relativeCompactPoints k K f) =
      (1+((-1 : T)^m)^s) * definingCoefficientSum ℓ n (algebraMap k K t) := by
  let K := FiniteField.Extension k 3 s
  letI : Fintype K := Fintype.ofFinite _
  letI : DecidableEq K := Classical.decEq _
  letI : CharP K 3 := inferInstanceAs (CharP (GaloisField 3 _) 3)
  let a := algebraMap k K t
  have extCard : Fintype.card K = q n^(m*s) := by
    rw [Fintype.card_eq_nat_card,FiniteField.natCard_extension,Nat.card_eq_fintype_card,card,← pow_mul]
  have signs := quadraticMinusOne_characteristicThree n (m*s) extCard
  have counts := relativePrymPair_counts k K n t
  change (Nat.card (relativeCompactPoints k K _) : T) - Nat.card (relativeCompactPoints k K _) = _
  rw [counts.1,counts.2,coefficient_projective_count,signs,Int.cast_pow,Int.cast_neg,Int.cast_one,pow_mul]

end Ree.DefiningField.PrymModel
