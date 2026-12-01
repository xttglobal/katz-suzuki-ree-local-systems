/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatFactorizationBase
public import Ree.BruhatRow0
public import Ree.BruhatRow1
public import Ree.BruhatRow2
public import Ree.BruhatRow3
public import Ree.BruhatRow4
public import Ree.BruhatRow5
public import Ree.BruhatRow6

@[expose] public noncomputable section

/-! # Explicit Bruhat factorization of the concrete Ree matrices

All entries are proved in the preceding row modules. The nonzero corner
comes from the De Medts–Weiss norm anisotropy proof.
-/

namespace Ree

theorem bruhat_entries (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) (i j : Fin 7) :
    bruhatEntry n a b c N i j := by
  fin_cases i
  · exact bruhat_row0 n a b c N hN hNeq j
  · exact bruhat_row1 n a b c N hN hNeq j
  · exact bruhat_row2 n a b c N hN hNeq j
  · exact bruhat_row3 n a b c N hN hNeq j
  · exact bruhat_row4 n a b c N hN hNeq j
  · exact bruhat_row5 n a b c N hN hNeq j
  · exact bruhat_row6 n a b c N hN hNeq j

theorem klmSigma_bruhat (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0) :
    let L := bruhatLeft n a b c
    let R := bruhatRight n a b c
    reeWeylGL n * klmSigmaGL n a b c * reeWeylGL n =
      klmSigmaGL n L.1 L.2.1 L.2.2 *
        klmTorusGL n (bruhatTorusParameter n (Units.mk0 _ hN)) *
        reeWeylGL n * klmSigmaGL n R.1 R.2.1 R.2.2 :=
  klmSigma_bruhat_of_entries n a b c hN (bruhat_entries n a b c _ hN rfl)

theorem matrixWeyl_sigma_mem_big (n : ℕ) (a b c : ReeField n)
    (habc : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    reeWeylGL n * klmSigmaGL n a b c * reeWeylGL n ∈ matrixBigCell n := by
  have hN : klmSigmaMatrix n a b c 0 6 ≠ 0 :=
    fun hh => habc ((klmSigmaMatrix_corner_eq_zero_iff n a b c).mp hh)
  rw [klmSigma_bruhat n a b c hN, matrixBigCell_eq_doubleCoset]
  have hL := (klmBorelGL n).range.mul_mem
    (klmSigmaGL_mem_borel n (bruhatLeft n a b c).1
      (bruhatLeft n a b c).2.1 (bruhatLeft n a b c).2.2)
    (klmTorus_mem_matrixBorelCell n (bruhatTorusParameter n (Units.mk0 _ hN)))
  obtain ⟨l,hl⟩ := hL
  obtain ⟨r,hr⟩ := klmSigmaGL_mem_borel n (bruhatRight n a b c).1
    (bruhatRight n a b c).2.1 (bruhatRight n a b c).2.2
  exact ⟨l,r,by rw [hl,hr]⟩

end Ree
