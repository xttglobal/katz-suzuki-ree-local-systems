/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatMatrixProduct

@[expose] public noncomputable section

namespace Ree

open Matrix

theorem bruhatTorus_val (n : ℕ) (N : ReeField n) (hN : N ≠ 0) :
    (klmTorusGL n (bruhatTorusParameter n (Units.mk0 N hN)) :
      Matrix (Fin 7) (Fin 7) (ReeField n)) = Matrix.diagonal (bruhatDiagonal n N) := by
  change Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  simpa only [Units.val_mk0, bruhatDiagonal] using
    bruhatTorusWeights n (Units.mk0 N hN)

theorem klmSigma_bruhat_of_entries (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0)
    (he : ∀ i j, bruhatEntry n a b c (klmSigmaMatrix n a b c 0 6) i j) :
    let L := bruhatLeft n a b c
    let R := bruhatRight n a b c
    reeWeylGL n * klmSigmaGL n a b c * reeWeylGL n =
      klmSigmaGL n L.1 L.2.1 L.2.2 *
        klmTorusGL n (bruhatTorusParameter n (Units.mk0 _ hN)) *
        reeWeylGL n * klmSigmaGL n R.1 R.2.1 R.2.2 := by
  dsimp only
  let L := bruhatLeft n a b c
  let R := bruhatRight n a b c
  have hh : (reeWeylGL n * klmSigmaGL n a b c * reeWeylGL n) *
      (klmSigmaGL n R.1 R.2.1 R.2.2)⁻¹ =
      klmSigmaGL n L.1 L.2.1 L.2.2 *
        klmTorusGL n (bruhatTorusParameter n (Units.mk0 _ hN)) * reeWeylGL n := by
    apply Units.ext
    simp only [Units.val_mul, klmSigmaGL_val, klmSigmaGL_inv_val, bruhatTorus_val]
    exact bruhat_matrix_identity_of_entries n a b c _ he
  have hh' := congrArg (fun g => g * klmSigmaGL n R.1 R.2.1 R.2.2) hh
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh'

end Ree
