/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatLeftEntries

@[expose] public noncomputable section

namespace Ree

def sigmaBoundarySign (n : ℕ) (i : Fin 7) : ReeField n :=
  if i = 3 then -1 else 1

theorem sigmaBoundarySign_ne_zero (n : ℕ) (i : Fin 7) :
    sigmaBoundarySign n i ≠ 0 := by
  unfold sigmaBoundarySign
  split <;> simp

theorem sigmaBoundarySign_rev (n : ℕ) (i : Fin 7) :
    sigmaBoundarySign n i.rev = sigmaBoundarySign n i := by
  fin_cases i <;> simp [sigmaBoundarySign, Fin.rev]

/-- Signed reversal relates the inverse's last column to the original first row. -/
theorem klmSigmaInverse_column (n : ℕ) (a b c : ReeField n) (i : Fin 7) :
    klmSigmaInverse n a b c i 6 =
      sigmaBoundarySign n i * klmSigmaMatrix n a b c 0 i.rev := by
  fin_cases i <;>
    simp [klmSigmaInverse_eq, klmSigmaMatrix_eq, sigmaBoundarySign, Fin.rev] <;> ring

theorem klmSigmaInverse_boundary (n : ℕ) (a b c : ReeField n) :
    klmSigmaInverse n a b c 0 6 = klmSigmaMatrix n a b c 0 6 ∧
    klmSigmaInverse n a b c 1 6 = klmSigmaMatrix n a b c 0 5 ∧
    klmSigmaInverse n a b c 2 6 = klmSigmaMatrix n a b c 0 4 ∧
    klmSigmaInverse n a b c 0 3 = -klmSigmaMatrix n a b c 0 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sigmaBoundarySign, Fin.rev] using klmSigmaInverse_column n a b c 0
  · simpa [sigmaBoundarySign, Fin.rev] using klmSigmaInverse_column n a b c 1
  · simpa [sigmaBoundarySign, Fin.rev] using klmSigmaInverse_column n a b c 2
  · simp [klmSigmaInverse_eq, klmSigmaMatrix_eq]
    ring

end Ree
