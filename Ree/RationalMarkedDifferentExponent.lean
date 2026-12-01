/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedDifferentSum
public import Mathlib.Algebra.BigOperators.Intervals

/-! Exact exponent of the marked Borel different. This is the classical
Ree ramification calculation, as in Hansen–Pedersen (1993), pp. 102–103,
applied to the constructed extension and native different. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

def markedDifferentExponent (n : ℕ) : ℕ :=
  (borelOrder n - 1) + (q n^3 - 1) + 3*h n*(q n^2 - 1) + q n*(q n - 1)

theorem markedLower_ramification_sum (n : ℕ) :
    (∑ i ∈ Finset.range (q n+3*h n+2),
      (Nat.card (markedLowerRamificationGroup n i) - 1)) = markedDifferentExponent n := by
  let f (i : ℕ) := Nat.card (markedLowerRamificationGroup n i) - 1
  have hz : markedLowerRamificationGroup n 0 = ⊤ := by
    change (LaurentTower.lowerRamificationGroup n 0).comap _ = ⊤
    rw [LaurentTower.lowerRamificationGroup_zero, Subgroup.comap_top]
  have hf (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q n+3*h n+1) :
      f i = (if i ≤ 1 then q n^3 else if i ≤ 3*h n+1 then q n^2 else q n) - 1 := by
    exact congrArg (fun x : ℕ => x - 1) (markedLowerRamificationGroup_card n i hi hi')
  change (∑ i ∈ Finset.range (q n+3*h n+2), f i) = _
  rw [Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive f (by omega : 0 ≤ 1) (by omega : 1 ≤ q n+3*h n+2),
    ← Finset.sum_Ico_consecutive f (by omega : 1 ≤ 2) (by omega : 2 ≤ q n+3*h n+2),
    ← Finset.sum_Ico_consecutive f (by omega : 2 ≤ 3*h n+2)
      (by omega : 3*h n+2 ≤ q n+3*h n+2)]
  have h0 : (∑ i ∈ Finset.Ico 0 1, f i) = borelOrder n - 1 := by
    rw [show Finset.Ico 0 1 = {0} by decide, Finset.sum_singleton]
    dsimp only [f]
    rw [hz, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (BorelGroup n)) ≃* BorelGroup n).toEquiv,
      borelGroup_card]
  have h1 : (∑ i ∈ Finset.Ico 1 2, f i) = q n^3 - 1 := by
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, hf 1 le_rfl (by omega)]
    simp
  have h2 : (∑ i ∈ Finset.Ico 2 (3*h n+2), f i) = 3*h n*(q n^2 - 1) := by
    have hp (i : ℕ) (hi : i ∈ Finset.Ico 2 (3*h n+2)) : f i = q n^2 - 1 := by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
      rw [hf i (by omega) (by omega)]
      simp only [show ¬ i ≤ 1 by omega, show i ≤ 3*h n+1 by omega, if_false, if_true]
    rw [Finset.sum_congr rfl hp]
    simp
  have h3 : (∑ i ∈ Finset.Ico (3*h n+2) (q n+3*h n+2), f i) = q n*(q n-1) := by
    have hp (i : ℕ) (hi : i ∈ Finset.Ico (3*h n+2) (q n+3*h n+2)) : f i = q n - 1 := by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
      rw [hf i (by omega) (by omega)]
      simp only [show ¬ i ≤ 1 by omega, show ¬ i ≤ 3*h n+1 by omega, if_false]
    rw [Finset.sum_congr rfl hp]
    simp [show q n+3*h n+2-(3*h n+2) = q n by omega]
  rw [h0, h1, h2, h3]
  dsimp only [markedDifferentExponent]
  omega

theorem markedDifferent_eq_maximalIdeal_pow (n : ℕ) :
    differentIdeal (baseValuationRing n) (valuationRing n) =
      IsLocalRing.maximalIdeal (valuationRing n) ^ markedDifferentExponent n := by
  rw [markedDifferent_eq_lower_sum, markedLower_ramification_sum]

end Ree.RationalEquationField
