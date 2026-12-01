/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatLastRow

@[expose] public noncomputable section

namespace Ree

/-- Inverse-column reversal turns the last cleared column into matrix inverse cancellation. -/
theorem bruhat_last_column (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) (i : Fin 7) :
    bruhatEntry n a b c N i 6 := by
  have hcorner : klmSigmaMatrix n a b c 0 6 ≠ 0 := hNeq ▸ hN
  have hsum : (∑ k : Fin 7, klmSigmaMatrix n a b c i.rev k.rev *
      klmSigmaInverse n a b c k.rev 6) =
      (klmSigmaMatrix n a b c * klmSigmaInverse n a b c) i.rev 6 := by
    exact Equiv.sum_comp Fin.revPerm
      (fun k => klmSigmaMatrix n a b c i.rev k * klmSigmaInverse n a b c k 6)
  dsimp only [bruhatEntry]
  simp_rw [bruhatRight_inverse_column n a b c hcorner, ← hNeq, ← mul_div_assoc]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum, klmSigmaMatrix_mul_inverse]
  fin_cases i <;> simp [Matrix.one_apply, klmSigmaMatrix_eq, bruhatDiagonal, Fin.rev]

end Ree
