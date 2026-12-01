/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossBorelPermutation

/-! Exact finite ramification sums for the marked-point permutation
representation. This proves the representation calculation; identifying
its Artin sum with the different of the rational intermediate cover still
requires a separate conductor–different theorem. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

theorem reeMarkedLower_zero (n : ℕ) : markedLowerRamificationGroup n 0 = ⊤ := by
  change (LaurentTower.lowerRamificationGroup n 0).comap _ = ⊤
  rw [LaurentTower.lowerRamificationGroup_zero, Subgroup.comap_top]

theorem reeLowerPermutation_invariants_after_last (n i : ℕ)
    (hi : q n+3*h n+2 ≤ i) :
    Module.finrank ℚ (reeLowerPermutation n i).invariants =
      Module.finrank ℚ (MatrixMarkedCosets n → ℚ) := by
  letI : Subsingleton (markedLowerRamificationGroup n i) := by
    rw [markedLowerRamificationGroup_trivial n i hi]
    infer_instance
  have he : (reeLowerPermutation n i).invariants = ⊤ := by
    apply top_unique
    intro f _ g
    have hg : g = 1 := Subsingleton.elim _ _
    rw [hg, map_one]
    rfl
  rw [he, finrank_top]

def reeMarkedPermutationSwanSum (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.Ico 1 (q n + 3*h n + 2),
    (Nat.card (markedLowerRamificationGroup n i) : ℚ) / Nat.card (BorelGroup n) *
      ((Module.finrank ℚ (MatrixMarkedCosets n → ℚ) : ℚ) -
        Module.finrank ℚ (reeLowerPermutation n i).invariants)

theorem reeMarkedPermutationSwanSum_cutoff (n N : ℕ)
    (hN : q n+3*h n+2 ≤ N) :
    (∑ i ∈ Finset.Ico 1 N,
      (Nat.card (markedLowerRamificationGroup n i) : ℚ) / Nat.card (BorelGroup n) *
        ((Module.finrank ℚ (MatrixMarkedCosets n → ℚ) : ℚ) -
          Module.finrank ℚ (reeLowerPermutation n i).invariants)) =
      reeMarkedPermutationSwanSum n := by
  let f (i : ℕ) : ℚ :=
    (Nat.card (markedLowerRamificationGroup n i) : ℚ) / Nat.card (BorelGroup n) *
      ((Module.finrank ℚ (MatrixMarkedCosets n → ℚ) : ℚ) -
        Module.finrank ℚ (reeLowerPermutation n i).invariants)
  change (∑ i ∈ Finset.Ico 1 N, f i) = ∑ i ∈ Finset.Ico 1 (q n+3*h n+2), f i
  rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ q n+3*h n+2) hN]
  suffices (∑ i ∈ Finset.Ico (q n+3*h n+2) N, f i) = 0 by rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro i hi
  dsimp only [f]
  rw [reeLowerPermutation_invariants_after_last n i (Finset.mem_Ico.mp hi).1, sub_self, mul_zero]

theorem reeMarkedPermutationSwanSum_blocks (n : ℕ) :
    reeMarkedPermutationSwanSum n =
      (q n : ℚ)^3 / (q n^3*(q n-1)) * ((q n : ℚ)^3-1) +
      (3*h n : ℕ) * ((q n : ℚ)^2 / (q n^3*(q n-1)) * ((q n : ℚ)^3-q n)) +
      (q n : ℚ) * ((q n : ℚ) / (q n^3*(q n-1)) * ((q n : ℚ)^3-(q n : ℚ)^2)) := by
  let f (i : ℕ) : ℚ :=
    (Nat.card (markedLowerRamificationGroup n i) : ℚ) / Nat.card (BorelGroup n) *
      ((Module.finrank ℚ (MatrixMarkedCosets n → ℚ) : ℚ) -
        Module.finrank ℚ (reeLowerPermutation n i).invariants)
  have hb : (Nat.card (BorelGroup n) : ℚ) = (q n : ℚ)^3 * (q n-1) := by
    rw [borelGroup_card, borelOrder, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (q_pos n), Nat.cast_one]
  have hf (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q n+3*h n+1) :
      f i = (if i ≤ 1 then (q n : ℚ)^3 else if i ≤ 3*h n+1 then (q n : ℚ)^2
        else q n) / ((q n : ℚ)^3*(q n-1)) *
        (((q n : ℚ)^3+1) -
          (if i ≤ 1 then (2 : ℚ) else if i ≤ 3*h n+1 then (q n : ℚ)+1 else (q n : ℚ)^2+1)) := by
    dsimp only [f]
    rw [markedLowerRamificationGroup_card n i hi hi',
      reeLowerPermutation_invariants_finrank n i hi hi', reeMarkedPermutation_finrank, hb]
    simp only [Nat.cast_ite, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  change (∑ i ∈ Finset.Ico 1 (q n+3*h n+2), f i) = _
  rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ 2) (by omega : 2 ≤ q n+3*h n+2),
    ← Finset.sum_Ico_consecutive f (by omega : 2 ≤ 3*h n+2)
      (by omega : 3*h n+2 ≤ q n+3*h n+2)]
  have hP : (∑ i ∈ Finset.Ico 1 2, f i) =
      (q n : ℚ)^3 / (q n^3*(q n-1)) * ((q n : ℚ)^3-1) := by
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, hf 1 le_rfl (by omega)]
    simp only [le_refl, if_true]
    ring
  have hQ : (∑ i ∈ Finset.Ico 2 (3*h n+2), f i) =
      (3*h n : ℕ) * ((q n : ℚ)^2 / (q n^3*(q n-1)) * ((q n : ℚ)^3-q n)) := by
    have hp (i : ℕ) (hi : i ∈ Finset.Ico 2 (3*h n+2)) :
        f i = (q n : ℚ)^2 / (q n^3*(q n-1)) * ((q n : ℚ)^3-q n) := by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
      rw [hf i (by omega) (by omega)]
      simp only [show ¬ i ≤ 1 by omega, show i ≤ 3*h n+1 by omega, if_false, if_true]
      ring
    rw [Finset.sum_congr rfl hp]
    simp
  have hZ : (∑ i ∈ Finset.Ico (3*h n+2) (q n+3*h n+2), f i) =
      (q n : ℚ) * ((q n : ℚ) / (q n^3*(q n-1)) * ((q n : ℚ)^3-(q n : ℚ)^2)) := by
    have hp (i : ℕ) (hi : i ∈ Finset.Ico (3*h n+2) (q n+3*h n+2)) :
        f i = (q n : ℚ) / (q n^3*(q n-1)) * ((q n : ℚ)^3-(q n : ℚ)^2) := by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
      rw [hf i (by omega) (by omega)]
      simp only [show ¬ i ≤ 1 by omega, show ¬ i ≤ 3*h n+1 by omega, if_false]
      ring
    rw [Finset.sum_congr rfl hp]
    simp [show q n+3*h n+2-(3*h n+2) = q n by omega]
  rw [hP, hQ, hZ]
  ring

theorem reeMarkedPermutationSwanSum_eq (n : ℕ) :
    reeMarkedPermutationSwanSum n = ((q n : ℚ)+1) * (a n : ℚ) := by
  rw [reeMarkedPermutationSwanSum_blocks]
  have hq : (q n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q_pos n).ne'
  have hq1 : (q n : ℚ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (q_gt_one n).ne')
  have ha : (a n : ℚ) = q n+3*(h n : ℚ)+1 := by
    simp only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [ha]
  push_cast
  field_simp
  ring

def reeMarkedPermutationArtinSum (n : ℕ) : ℚ :=
  (Module.finrank ℚ (MatrixMarkedCosets n → ℚ) : ℚ) -
    Module.finrank ℚ (reeBorelPermutation n).invariants + reeMarkedPermutationSwanSum n

theorem reeMarkedPermutationArtinSum_eq (n : ℕ) :
    reeMarkedPermutationArtinSum n =
      (q n : ℚ)^3 - 1 + ((q n : ℚ)+1)*(a n : ℚ) := by
  rw [reeMarkedPermutationArtinSum, reeMarkedPermutation_finrank,
    reeBorelPermutation_invariants_finrank, reeMarkedPermutationSwanSum_eq]
  push_cast
  ring

/-- The remaining numerical term for degree q³+1. This is an identity in
ℚ, not an assertion that a global Riemann–Hurwitz formula holds. -/
theorem reeMarkedPermutationArtinSum_complement (n : ℕ) :
    2*(q n : ℚ)^3 - reeMarkedPermutationArtinSum n =
      ((q n : ℚ)^3+1) * (1 - 1/(e n : ℚ)) := by
  have he : (e n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (e_pos n).ne'
  have hN : (q n : ℚ)^3+1 = ((q n : ℚ)+1)*(e n : ℚ)*(a n : ℚ) := by
    exact_mod_cast ((q_cube_add_one n).trans (by rw [D_eq_e_mul_a, mul_assoc]))
  have hr : ((q n : ℚ)+1)*(a n : ℚ) = ((q n : ℚ)^3+1)/(e n : ℚ) := by
    apply (eq_div_iff he).mpr
    rw [hN]
    ring
  rw [reeMarkedPermutationArtinSum_eq, hr, mul_sub, mul_one, one_div, ← div_eq_mul_inv]
  ring

end Ree.RationalEquationField
