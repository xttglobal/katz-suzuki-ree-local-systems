/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatCells
public import Mathlib.Data.Set.Card

@[expose] public noncomputable section

/-! # Cardinalities of the concrete candidate Bruhat cells

These give an unconditional lower bound for the generated matrix group.
Equality still requires exhaustion by the two cells.
-/

namespace Ree

theorem matrixBorelCell_card (n : ℕ) : Nat.card (matrixBorelCell n) = borelOrder n := by
  change Nat.card (Set.range (klmBorelGL n)) = _
  rw [Nat.card_range_of_injective (klmBorelGL_injective n), borelGroup_card]

theorem matrixBigCell_card (n : ℕ) : Nat.card (matrixBigCell n) = q n^3 * borelOrder n := by
  rw [matrixBigCell, Nat.card_range_of_injective (matrixBigParam_injective n),
    Nat.card_prod, threeGroup_card, borelGroup_card]

/-- The union of the two cells already has the expected Ree order. -/
theorem matrixBruhatCells_card (n : ℕ) : Nat.card (matrixBruhatCells n) = reeOrder n := by
  change (matrixBorelCell n ∪ matrixBigCell n).ncard = _
  rw [Set.ncard_union_eq (matrixBorelCell_disjoint_bigCell n),
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, matrixBorelCell_card, matrixBigCell_card,
    reeOrder_eq]
  ring

theorem reeOrder_le_matrixGroup_card (n : ℕ) : reeOrder n ≤ Nat.card (ReeMatrixGroup n) := by
  rw [← matrixBruhatCells_card]
  exact Set.ncard_mono (matrixBruhatCells_subset_group n)

end Ree
