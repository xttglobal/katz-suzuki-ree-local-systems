/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GramEntries
public import Ree.SigmaInverseBoundary
public import Ree.BruhatInverses

@[expose] public noncomputable section

namespace Ree

/-- The inverse is the signed reversed transpose for the concrete Gram form. -/
theorem klmSigmaInverse_adjoint (n : ℕ) (a b c : ReeField n) (i j : Fin 7) :
    klmSigmaInverse n a b c i j = sigmaBoundarySign n i * sigmaBoundarySign n j *
      klmSigmaMatrix n a b c j.rev i.rev := by
  fin_cases i <;> fin_cases j <;>
    simp [klmSigmaInverse_eq, klmSigmaMatrix_eq, sigmaBoundarySign, Fin.rev] <;> ring_char3

theorem klmSigma_gram_intertwines (n : ℕ) (a b c : ReeField n) :
    (klmSigmaMatrix n a b c).transpose * reeGramMatrix (ReeField n) =
      reeGramMatrix (ReeField n) * klmSigmaInverse n a b c := by
  ext i j
  rw [mul_reeGram_entry, reeGram_mul_entry]
  change klmSigmaMatrix n a b c j.rev i * sigmaBoundarySign n j =
    sigmaBoundarySign n i * klmSigmaInverse n a b c i.rev j
  rw [klmSigmaInverse_adjoint, sigmaBoundarySign_rev, Fin.rev_rev]
  have hs : sigmaBoundarySign n i * sigmaBoundarySign n i = 1 := by
    unfold sigmaBoundarySign
    split <;> simp
  calc
    _ = (sigmaBoundarySign n i * sigmaBoundarySign n i) *
        (sigmaBoundarySign n j * klmSigmaMatrix n a b c j.rev i) := by rw [hs]; ring
    _ = _ := by ring

theorem klmSigma_preserves_gram (n : ℕ) (a b c : ReeField n) :
    (klmSigmaMatrix n a b c).transpose * reeGramMatrix (ReeField n) *
      klmSigmaMatrix n a b c = reeGramMatrix (ReeField n) := by
  have hi : klmSigmaInverse n a b c * klmSigmaMatrix n a b c = 1 := by
    have hh := congrArg Units.val (inv_mul_cancel (klmSigmaGL n a b c))
    simpa only [Units.val_mul, Units.val_one, klmSigmaGL_inv_val, klmSigmaGL_val] using hh
  rw [klmSigma_gram_intertwines, mul_assoc, hi, mul_one]

end Ree
