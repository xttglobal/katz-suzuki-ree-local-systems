/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixGroup

@[expose] public noncomputable section

namespace Ree

open Matrix

theorem reeWeyl_mul_entry {k : Type*} [CommRing k]
    (M : Matrix (Fin 7) (Fin 7) k) (i j : Fin 7) :
    (reeWeylMatrix k * M) i j = -M i.rev j := by
  fin_cases i <;> simp [reeWeylMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Fin.rev]

theorem mul_reeWeyl_entry {k : Type*} [CommRing k]
    (M : Matrix (Fin 7) (Fin 7) k) (i j : Fin 7) :
    (M * reeWeylMatrix k) i j = -M i j.rev := by
  fin_cases j <;> simp [reeWeylMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Fin.rev]

theorem reeWeyl_conj_entry {k : Type*} [CommRing k]
    (M : Matrix (Fin 7) (Fin 7) k) (i j : Fin 7) :
    (reeWeylMatrix k * M * reeWeylMatrix k) i j = M i.rev j.rev := by
  rw [mul_reeWeyl_entry, reeWeyl_mul_entry, neg_neg]

theorem klmMatrix_lower_entry (n : ℕ) (t u v : ReeField n)
    (i j : Fin 7) (hij : j < i) : klmMatrix n t u v i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [klmMatrix]

theorem klmBorelGL_lower_entry (n : ℕ) (g : BorelGroup n)
    (i j : Fin 7) (hij : j < i) :
    (klmBorelGL n g : Matrix (Fin 7) (Fin 7) (ReeField n)) i j = 0 := by
  change (klmMatrix n (klmCoordinates n g.left).1 (klmCoordinates n g.left).2.1
    (klmCoordinates n g.left).2.2 * Matrix.diagonal (fun k =>
      (klmTorusWeights n (thetaUnit n (thetaUnit n g.right)) k).val)) i j = 0
  rw [Matrix.mul_diagonal, klmMatrix_lower_entry n _ _ _ i j hij, zero_mul]

/-- The opposite wild subgroup intersects the Borel subgroup trivially. -/
theorem reeWeyl_wild_mem_borel_iff (n : ℕ) (p : ThreeGroup n (ReeField n)) :
    reeWeylGL n * klmWildGL n p * reeWeylGL n ∈ (klmBorelGL n).range ↔ p = 1 := by
  constructor
  · rintro ⟨b, hb⟩
    have he (i j : Fin 7) (hij : j < i) : klmWildMatrixHom n p i.rev j.rev = 0 := by
      have hh := klmBorelGL_lower_entry n b i j hij
      rw [hb] at hh
      change (reeWeylMatrix (ReeField n) * klmWildMatrixHom n p *
        reeWeylMatrix (ReeField n)) i j = 0 at hh
      rwa [reeWeyl_conj_entry] at hh
    have ht : (klmCoordinates n p).1 = 0 := by
      simpa [klmWildMatrixHom, klmMatrix, Fin.rev] using he 5 4 (by decide)
    have hu : (klmCoordinates n p).2.1 = 0 := by
      apply (reeTheta n).injective
      simpa [klmWildMatrixHom, klmMatrix, Fin.rev] using he 6 4 (by decide)
    have hv : (klmCoordinates n p).2.2 = 0 := by
      apply (reeTheta n).injective
      simpa [klmWildMatrixHom, klmMatrix, Fin.rev, ht, hu] using he 4 1 (by decide)
    apply (klmCoordinates n).injective
    have hone : klmCoordinates n 1 = (0, 0, 0) := by simp [klmCoordinates]
    rw [hone]
    exact Prod.ext ht (Prod.ext hu hv)
  · rintro rfl
    simp

end Ree
