/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatRightRow
public import Ree.BruhatInverses

@[expose] public noncomputable section

namespace Ree

/-- The last cleared Bruhat row is sparse multiplication of the normalized first row. -/
theorem bruhat_last_row (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) (j : Fin 7) :
    bruhatEntry n a b c N 6 j := by
  have hcorner : klmSigmaMatrix n a b c 0 6 ≠ 0 := hNeq ▸ hN
  let R := bruhatRight n a b c
  have hrow (k : Fin 7) : klmSigmaMatrix n a b c 0 k.rev =
      N * klmSigmaMatrix n R.1 R.2.1 R.2.2 0 k := by
    rw [bruhatRight_row n a b c hcorner k, ← hNeq]
    field_simp
  dsimp only [bruhatEntry]
  change (∑ k : Fin 7, klmSigmaMatrix n a b c 0 k.rev *
      klmSigmaInverse n R.1 R.2.1 R.2.2 k j) = _
  simp_rw [hrow, mul_assoc]
  rw [← Finset.mul_sum, ← Matrix.mul_apply, klmSigmaMatrix_mul_inverse]
  fin_cases j <;> simp [Matrix.one_apply, klmSigmaMatrix_eq, bruhatDiagonal, Fin.rev]

end Ree
