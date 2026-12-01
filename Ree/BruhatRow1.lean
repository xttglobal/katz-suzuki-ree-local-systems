/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.SigmaColumnReconstruction
public import Ree.BruhatColumnZero

@[expose] public noncomputable section

namespace Ree

private theorem entry_1_1 (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) :
    bruhatEntry n a b c N 1 1 := by
  have hcorner : klmSigmaMatrix n a b c 0 6 ≠ 0 := hNeq ▸ hN
  have hNN : reeTitsTheta n N ≠ 0 := (map_ne_zero (reeTitsTheta n)).mpr hN
  unfold bruhatEntry
  dsimp only
  rw [bruhatRight_inverse_reduced n a b c hcorner,
    bruhatLeft_matrix_reduced n a b c hcorner]
  simp [-mul_eq_zero, sigmaColumnMatrix, bruhatDiagonal,
    Fin.rev, Fin.sum_univ_succ] <;>
    simp only [bruhatLeft, bruhatRight, ← hNeq] <;>
    simp [-mul_eq_zero, klmSigmaMatrix_eq, klmSigmaInverse_eq,
      map_neg, map_sub, map_add, map_mul, map_pow] <;>
    field_simp <;>
    (try simp only [hNeq]) <;>
    (try simp [-mul_eq_zero, klmSigmaMatrix_eq, map_sub, map_add, map_mul, map_pow]) <;>
    ring_char3

private theorem entry_1_2 (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) :
    bruhatEntry n a b c N 1 2 := by
  have hcorner : klmSigmaMatrix n a b c 0 6 ≠ 0 := hNeq ▸ hN
  have hNN : reeTitsTheta n N ≠ 0 := (map_ne_zero (reeTitsTheta n)).mpr hN
  unfold bruhatEntry
  dsimp only
  rw [bruhatRight_inverse_reduced n a b c hcorner,
    bruhatLeft_matrix_reduced n a b c hcorner]
  simp [-mul_eq_zero, sigmaColumnMatrix, bruhatDiagonal,
    Fin.rev, Fin.sum_univ_succ] <;>
    simp only [bruhatLeft, bruhatRight, ← hNeq] <;>
    simp [-mul_eq_zero, klmSigmaMatrix_eq, klmSigmaInverse_eq,
      map_neg, map_sub, map_add, map_mul, map_pow] <;>
    field_simp <;>
    (try simp only [hNeq]) <;>
    (try simp [-mul_eq_zero, klmSigmaMatrix_eq, map_sub, map_add, map_mul, map_pow]) <;>
    ring_char3

private theorem entry_1_3 (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) :
    bruhatEntry n a b c N 1 3 := by
  have hcorner : klmSigmaMatrix n a b c 0 6 ≠ 0 := hNeq ▸ hN
  have hNN : reeTitsTheta n N ≠ 0 := (map_ne_zero (reeTitsTheta n)).mpr hN
  unfold bruhatEntry
  dsimp only
  rw [bruhatRight_inverse_reduced n a b c hcorner,
    bruhatLeft_matrix_reduced n a b c hcorner]
  simp [-mul_eq_zero, sigmaColumnMatrix, bruhatDiagonal,
    Fin.rev, Fin.sum_univ_succ] <;>
    simp only [bruhatLeft, bruhatRight, ← hNeq] <;>
    simp [-mul_eq_zero, klmSigmaMatrix_eq, klmSigmaInverse_eq,
      map_neg, map_sub, map_add, map_mul, map_pow] <;>
    field_simp <;>
    (try simp only [hNeq]) <;>
    (try simp [-mul_eq_zero, klmSigmaMatrix_eq, map_sub, map_add, map_mul, map_pow]) <;>
    ring_char3

private theorem entry_1_4 (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) :
    bruhatEntry n a b c N 1 4 := by
  have hcorner : klmSigmaMatrix n a b c 0 6 ≠ 0 := hNeq ▸ hN
  have hNN : reeTitsTheta n N ≠ 0 := (map_ne_zero (reeTitsTheta n)).mpr hN
  unfold bruhatEntry
  dsimp only
  rw [bruhatRight_inverse_reduced n a b c hcorner,
    bruhatLeft_matrix_reduced n a b c hcorner]
  simp [-mul_eq_zero, sigmaColumnMatrix, bruhatDiagonal,
    Fin.rev, Fin.sum_univ_succ] <;>
    simp only [bruhatLeft, bruhatRight, ← hNeq] <;>
    simp [-mul_eq_zero, klmSigmaMatrix_eq, klmSigmaInverse_eq,
      map_neg, map_sub, map_add, map_mul, map_pow] <;>
    field_simp <;>
    (try simp only [hNeq]) <;>
    (try simp [-mul_eq_zero, klmSigmaMatrix_eq, map_sub, map_add, map_mul, map_pow]) <;>
    ring_char3

private theorem entry_1_5 (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) :
    bruhatEntry n a b c N 1 5 := by
  have hcorner : klmSigmaMatrix n a b c 0 6 ≠ 0 := hNeq ▸ hN
  have hNN : reeTitsTheta n N ≠ 0 := (map_ne_zero (reeTitsTheta n)).mpr hN
  unfold bruhatEntry
  dsimp only
  rw [bruhatRight_inverse_reduced n a b c hcorner,
    bruhatLeft_matrix_reduced n a b c hcorner]
  simp [-mul_eq_zero, sigmaColumnMatrix, bruhatDiagonal,
    Fin.rev, Fin.sum_univ_succ] <;>
    simp only [bruhatLeft, bruhatRight, ← hNeq] <;>
    simp [-mul_eq_zero, klmSigmaMatrix_eq, klmSigmaInverse_eq,
      map_neg, map_sub, map_add, map_mul, map_pow] <;>
    field_simp <;>
    (try simp only [hNeq]) <;>
    (try simp [-mul_eq_zero, klmSigmaMatrix_eq, map_sub, map_add, map_mul, map_pow]) <;>
    ring_char3

theorem bruhat_row1 (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) (j : Fin 7) :
    bruhatEntry n a b c N 1 j := by
  fin_cases j
  · exact bruhat_column0 n a b c N hN hNeq 1
  · exact entry_1_1 n a b c N hN hNeq
  · exact entry_1_2 n a b c N hN hNeq
  · exact entry_1_3 n a b c N hN hNeq
  · exact entry_1_4 n a b c N hN hNeq
  · exact entry_1_5 n a b c N hN hNeq
  · exact bruhat_last_column n a b c N hN hNeq 1

end Ree
