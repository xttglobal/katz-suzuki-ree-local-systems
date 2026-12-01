/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixCharacters
public import Mathlib.GroupTheory.IsPerfect

@[expose] public noncomputable section

/-! # Perfectness of the concrete Ree matrix group -/

namespace Ree

theorem matrixGroup_perfect (n : ℕ) (hn : 1 ≤ n) : commutator (ReeMatrixGroup n) = ⊤ := by
  rw [← Abelianization.ker_of]
  exact matrixGroup_hom_ker_eq_top n hn Abelianization.of

end Ree
