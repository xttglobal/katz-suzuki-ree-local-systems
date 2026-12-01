/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.SigmaAdjoint
public import Ree.MatrixGenerators

@[expose] public noncomputable section

/-! Orthogonality from the checked inverse and sparse Gram identities. -/

namespace Ree

open Matrix

theorem klmMatrix_preserves_gram (n : ℕ) (t u v : ReeField n) :
    (klmMatrix n t u v).transpose * reeGramMatrix (ReeField n) * klmMatrix n t u v =
      reeGramMatrix (ReeField n) := by
  simpa only [klmSigmaMatrix, reeTitsTheta_reeTheta] using
    klmSigma_preserves_gram n (reeTheta n t) (reeTheta n u) (reeTheta n v)

theorem klmTorus_preserves_gram (n : ℕ) (z : (ReeField n)ˣ) :
    (klmTorusMatrixHom n z).transpose * reeGramMatrix (ReeField n) * klmTorusMatrixHom n z =
      reeGramMatrix (ReeField n) := by
  have hw (i : Fin 7) : klmTorusWeights n z i * klmTorusWeights n z i.rev = 1 := by
    fin_cases i <;> simp [klmTorusWeights, Fin.rev]
  have hv (i : Fin 7) : (klmTorusWeights n z i : ReeField n) *
      (klmTorusWeights n z i.rev : ReeField n) = 1 := by
    rw [← Units.val_mul, hw]
    rfl
  change (Matrix.diagonal (fun i => (klmTorusWeights n z i : ReeField n))).transpose *
    reeGramMatrix (ReeField n) * Matrix.diagonal (fun i => (klmTorusWeights n z i : ReeField n)) = _
  rw [Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, reeGram_entry]
  by_cases hj : j = i.rev
  · subst j
    rw [if_pos rfl]
    calc
      _ = (if i = 3 then -1 else 1) *
          ((klmTorusWeights n z i : ReeField n) * (klmTorusWeights n z i.rev : ReeField n)) := by ring
      _ = _ := by rw [hv]; simp
  · simp [hj]

theorem reeWeyl_preserves_gram (k : Type*) [CommRing k] :
    (reeWeylMatrix k).transpose * reeGramMatrix k * reeWeylMatrix k = reeGramMatrix k := by
  have ht : (reeWeylMatrix k).transpose = reeWeylMatrix k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reeWeylMatrix, Matrix.transpose_apply]
  rw [ht]
  ext i j
  rw [reeWeyl_conj_entry]
  fin_cases i <;> fin_cases j <;> simp [reeGramMatrix, Fin.rev]

theorem klmWild_preserves_gram (n : ℕ) (u : ThreeGroup n (ReeField n)) :
    (klmWildMatrixHom n u).transpose * reeGramMatrix (ReeField n) * klmWildMatrixHom n u =
      reeGramMatrix (ReeField n) := klmMatrix_preserves_gram n _ _ _

theorem klmBorel_preserves_gram (n : ℕ) (b : BorelGroup n) :
    ((klmBorelGL n b : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)).transpose *
      reeGramMatrix (ReeField n) * (klmBorelGL n b : Matrix (Fin 7) (Fin 7) (ReeField n)) =
      reeGramMatrix (ReeField n) := by
  change (klmWildMatrixHom n b.left * klmTorusMatrixHom n (thetaUnit n (thetaUnit n b.right))).transpose *
    reeGramMatrix (ReeField n) *
      (klmWildMatrixHom n b.left * klmTorusMatrixHom n (thetaUnit n (thetaUnit n b.right))) = _
  exact reeGram_mul_preserved (klmWild_preserves_gram n _) (klmTorus_preserves_gram n _)

theorem matrixGroup_preserves_gram (n : ℕ) (g : ReeMatrixGroup n) :
    ((g : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)).transpose *
      reeGramMatrix (ReeField n) * ((g : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) =
      reeGramMatrix (ReeField n) := by
  have hg := g.property
  change (g : GL (Fin 7) (ReeField n)) ∈ (ReeMatrixGroup n : Set _) at hg
  rw [matrixGroup_eq_bruhatCells] at hg
  rcases hg with ⟨b,hb⟩ | ⟨⟨u,b⟩,hb⟩
  · rw [← hb]
    exact klmBorel_preserves_gram n b
  · rw [← hb]
    change (klmWildMatrixHom n u * reeWeylMatrix (ReeField n) *
      (klmBorelGL n b : Matrix (Fin 7) (Fin 7) (ReeField n))).transpose *
      reeGramMatrix (ReeField n) *
      (klmWildMatrixHom n u * reeWeylMatrix (ReeField n) *
      (klmBorelGL n b : Matrix (Fin 7) (Fin 7) (ReeField n))) = _
    exact reeGram_mul_preserved
      (reeGram_mul_preserved (klmWild_preserves_gram n u) (reeWeyl_preserves_gram _))
      (klmBorel_preserves_gram n b)

theorem matrixGroup_preserves_bilinear (n : ℕ) (g : ReeMatrixGroup n)
    (x y : Fin 7 → ReeField n) :
    reeBilinear (ReeField n)
      (((g : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *ᵥ x)
      (((g : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *ᵥ y) = reeBilinear (ReeField n) x y :=
  reeBilinear_preserved_of_gram (matrixGroup_preserves_gram n g) x y

theorem matrixGroup_preserves_quadric (n : ℕ) (g : ReeMatrixGroup n)
    (x : Fin 7 → ReeField n) :
    reeQuadric (((g : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *ᵥ x) = reeQuadric x := by
  have hh := matrixGroup_preserves_bilinear n g x x
  simpa only [reeBilinear_self, neg_inj] using hh

end Ree
