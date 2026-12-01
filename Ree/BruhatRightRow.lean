/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatLeftColumn
public import Ree.SigmaInverseBoundary

@[expose] public noncomputable section

namespace Ree

theorem bruhatRight_inverse_column (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0) (i : Fin 7) :
    let R := bruhatRight n a b c
    klmSigmaInverse n R.1 R.2.1 R.2.2 i 6 =
      klmSigmaInverse n a b c i.rev 6 / klmSigmaMatrix n a b c 0 6 := by
  obtain ⟨h0, h1, h2, h3⟩ := klmSigmaInverse_boundary n a b c
  have hi : klmSigmaMatrix n (-a) (-b-a*reeTitsTheta n a)
      (-c+a^2*reeTitsTheta n a-a*b) 0 6 ≠ 0 := by
    change klmSigmaInverse n a b c 0 6 ≠ 0
    rwa [h0]
  have h := bruhatLeft_column n (-a) (-b-a*reeTitsTheta n a)
    (-c+a^2*reeTitsTheta n a-a*b) hi i
  dsimp only at h
  rw [bruhatLeft_matrix] at h
  change klmSigmaInverse n
      (klmSigmaInverse n a b c 1 6 / klmSigmaInverse n a b c 0 6)
      (-klmSigmaInverse n a b c 2 6 / klmSigmaInverse n a b c 0 6)
      ((klmSigmaInverse n a b c 1 6 / klmSigmaInverse n a b c 0 6) *
        (-klmSigmaInverse n a b c 2 6 / klmSigmaInverse n a b c 0 6) +
        klmSigmaInverse n a b c 0 3 / klmSigmaInverse n a b c 0 6) i 6 =
      klmSigmaInverse n a b c i.rev 6 / klmSigmaInverse n a b c 0 6 at h
  rw [h0, h1, h2, h3] at h
  simpa only [bruhatRight, sub_eq_add_neg, neg_div] using h

/-- The first row of the right Bruhat factor is obtained by normalized reversal. -/
theorem bruhatRight_row (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0) (j : Fin 7) :
    let R := bruhatRight n a b c
    klmSigmaMatrix n R.1 R.2.1 R.2.2 0 j =
      klmSigmaMatrix n a b c 0 j.rev / klmSigmaMatrix n a b c 0 6 := by
  have h := bruhatRight_inverse_column n a b c hN j.rev
  dsimp only at h ⊢
  rw [klmSigmaInverse_column, klmSigmaInverse_column, Fin.rev_rev,
    sigmaBoundarySign_rev] at h
  apply mul_left_cancel₀ (sigmaBoundarySign_ne_zero n j)
  simpa only [mul_div_assoc] using h

end Ree
