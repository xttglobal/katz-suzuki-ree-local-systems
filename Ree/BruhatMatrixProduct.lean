/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatInverses

@[expose] public noncomputable section

namespace Ree

open Matrix

theorem bruhat_matrix_identity_of_entries (n : ℕ) (a b c N : ReeField n)
    (he : ∀ i j, bruhatEntry n a b c N i j) :
    let L := bruhatLeft n a b c
    let R := bruhatRight n a b c
    (reeWeylMatrix _ * klmSigmaMatrix n a b c * reeWeylMatrix _) *
        klmSigmaInverse n R.1 R.2.1 R.2.2 =
      klmSigmaMatrix n L.1 L.2.1 L.2.2 * Matrix.diagonal (bruhatDiagonal n N) *
        reeWeylMatrix _ := by
  ext i j
  rw [mul_reeWeyl_entry, Matrix.mul_diagonal, Matrix.mul_apply]
  simpa only [bruhatEntry, reeWeyl_conj_entry, neg_mul] using he i j

end Ree
