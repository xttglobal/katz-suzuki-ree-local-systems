/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateActualResidualDifferent

/-! Exact branch counts for the original intermediate map, obtained from
its whole-fiber different sum and contribution bounds. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry
open scoped Classical BigOperators

theorem reeIntermediate_marked_mem_differential_branch (n : ℕ) :
    reeQuotientCurve n (markedPoint n) ∈ reeIntermediateDifferentialBranchLocus n := by
  by_contra hb
  have hz := (reeMarkedIntermediate_actual_fiber_different_sum n).symm.trans
    (reeIntermediateActualFiberDifferentSum_zero_off_branch n _ hb)
  exact (intermediateWildDifferentExponent_pos n).ne' (Nat.cast_injective hz)

theorem reeIntermediate_offMarked_differential_branch_unique (n : ℕ)
    (b c : gluedBaseScheme n) (hb : b ∈ reeIntermediateDifferentialBranchLocus n)
    (hc : c ∈ reeIntermediateDifferentialBranchLocus n)
    (hbm : b ≠ reeQuotientCurve n (markedPoint n))
    (hcm : c ≠ reeQuotientCurve n (markedPoint n)) : b = c := by
  by_contra hbc
  let B : {b : gluedBaseScheme n // b ≠ reeQuotientCurve n (markedPoint n)} := ⟨b, hbm⟩
  let C : {b : gluedBaseScheme n // b ≠ reeQuotientCurve n (markedPoint n)} := ⟨c, hcm⟩
  have hBC : B ≠ C := fun he => hbc (congrArg Subtype.val he)
  have hs := (reeIntermediateActualResidualDifferent_summable n).sum_le_tsum
    ({B, C} : Finset _) (fun _ _ => zero_le)
  rw [Finset.sum_pair hBC] at hs
  change reeIntermediateActualFiberDifferentSum n b + reeIntermediateActualFiberDifferentSum n c ≤
    reeIntermediateActualResidualDifferentSum n at hs
  rw [reeIntermediateActualResidualDifferentSum_eq] at hs
  have hbl := reeIntermediateCurve_offMarked_actual_branch_half_degree n b
    (reeIntermediateDifferentialBranchLocus_nonGeneric n b hb) hbm hb
  have hcl := reeIntermediateCurve_offMarked_actual_branch_half_degree n c
    (reeIntermediateDifferentialBranchLocus_nonGeneric n c hc) hcm hc
  have hl : 2 * ((q n ^ 3 + 1 : ℕ) : ℕ∞) ≤ 2 * (intermediateResidualDifferent n : ℕ∞) := by
    calc
      _ = ((q n ^ 3 + 1 : ℕ) : ℕ∞) + ((q n ^ 3 + 1 : ℕ) : ℕ∞) := by ring
      _ ≤ 2 * reeIntermediateActualFiberDifferentSum n b +
          2 * reeIntermediateActualFiberDifferentSum n c := add_le_add hbl hcl
      _ = 2 * (reeIntermediateActualFiberDifferentSum n b +
          reeIntermediateActualFiberDifferentSum n c) := by ring
      _ ≤ _ := mul_le_mul_right hs 2
  have hn : 2 * (q n ^ 3 + 1) ≤ 2 * intermediateResidualDifferent n := by exact_mod_cast hl
  have hr := intermediateResidualDifferent_lt_degree n
  omega

theorem reeIntermediate_zero_no_offMarked_differential_branch
    (b : gluedBaseScheme 0) (hb : b ∈ reeIntermediateDifferentialBranchLocus 0) :
    b = reeQuotientCurve 0 (markedPoint 0) := by
  by_contra hbm
  let B : {b : gluedBaseScheme 0 // b ≠ reeQuotientCurve 0 (markedPoint 0)} := ⟨b, hbm⟩
  have hs := (reeIntermediateActualResidualDifferent_summable 0).le_tsum B (fun _ _ => zero_le)
  change reeIntermediateActualFiberDifferentSum 0 b ≤ reeIntermediateActualResidualDifferentSum 0 at hs
  rw [reeIntermediateActualResidualDifferentSum_eq, intermediateResidualDifferent_zero, Nat.cast_zero] at hs
  have hl := reeIntermediateCurve_offMarked_actual_branch_half_degree 0 b
    (reeIntermediateDifferentialBranchLocus_nonGeneric 0 b hb) hbm hb
  rw [le_zero_iff.mp hs, mul_zero] at hl
  have hn : q 0 ^ 3 + 1 ≤ 0 := by exact_mod_cast hl
  omega

theorem reeIntermediate_zero_differential_branch_locus :
    reeIntermediateDifferentialBranchLocus 0 = {reeQuotientCurve 0 (markedPoint 0)} := by
  ext b
  exact ⟨fun hb => reeIntermediate_zero_no_offMarked_differential_branch b hb,
    fun hb => (Set.mem_singleton_iff.mp hb) ▸ reeIntermediate_marked_mem_differential_branch 0⟩

theorem reeIntermediate_positive_offMarked_differential_branch_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : gluedBaseScheme n, b ∈ reeIntermediateDifferentialBranchLocus n ∧
      b ≠ reeQuotientCurve n (markedPoint n) := by
  by_contra hnone
  have hz : ∀ b : {b : gluedBaseScheme n // b ≠ reeQuotientCurve n (markedPoint n)},
      reeIntermediateActualFiberDifferentSum n b.val = 0 := fun b =>
    reeIntermediateActualFiberDifferentSum_zero_off_branch n b.val
      (fun hb => hnone ⟨b.val, hb, b.property⟩)
  have hs := reeIntermediateActualResidualDifferentSum_eq n
  simp only [reeIntermediateActualResidualDifferentSum, hz, tsum_zero] at hs
  exact (intermediateResidualDifferent_pos hn).ne' (Nat.cast_injective hs.symm)

theorem reeIntermediate_positive_differential_branch_locus {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : gluedBaseScheme n, b ≠ reeQuotientCurve n (markedPoint n) ∧
      reeIntermediateDifferentialBranchLocus n = {reeQuotientCurve n (markedPoint n), b} := by
  obtain ⟨b, hb, hbm⟩ := reeIntermediate_positive_offMarked_differential_branch_exists hn
  refine ⟨b, hbm, Set.ext fun c => ?_⟩
  constructor
  · intro hc
    by_cases hcm : c = reeQuotientCurve n (markedPoint n)
    · exact Set.mem_insert_iff.mpr (Or.inl hcm)
    · exact Set.mem_insert_iff.mpr (Or.inr
        (reeIntermediate_offMarked_differential_branch_unique n c b hc hb hcm hbm))
  · rintro (rfl | rfl)
    · exact reeIntermediate_marked_mem_differential_branch n
    · exact hb

theorem reeIntermediate_differential_branch_card (n : ℕ) :
    (reeIntermediateDifferentialBranchLocus n).ncard = if n = 0 then 1 else 2 := by
  by_cases hn : n = 0
  · subst n
    rw [reeIntermediate_zero_differential_branch_locus]
    simp
  · obtain ⟨b, hb, he⟩ := reeIntermediate_positive_differential_branch_locus (show 1 ≤ n by omega)
    rw [he]
    simp [hn, hb.symm]

end Ree.RationalEquationField
