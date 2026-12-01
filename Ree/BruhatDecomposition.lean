/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatFactorization
public import Ree.BruhatClosure

@[expose] public noncomputable section

/-! # Bruhat decomposition and exact order of the concrete Ree matrix group -/

namespace Ree

open Matrix

theorem matrixWeyl_wild_mem_cells (n : ℕ) (p : ThreeGroup n (ReeField n)) :
    reeWeylGL n * klmWildGL n p * reeWeylGL n ∈ matrixBruhatCells n := by
  by_cases hp : p = 1
  · subst p
    simp only [map_one, mul_one, reeWeylGL_sq]
    exact Or.inl ((klmBorelGL n).range.one_mem)
  · let a := reeTheta n (klmCoordinates n p).1
    let b := reeTheta n (klmCoordinates n p).2.1
    let c := reeTheta n (klmCoordinates n p).2.2
    have heq : klmSigmaGL n a b c = klmWildGL n p := klmSigmaGL_coordinates n p
    have hN : klmSigmaMatrix n a b c 0 6 ≠ 0 := by
      intro hz
      apply hp
      apply (klmWild_corner_eq_zero_iff n p).mp
      have hh := congrArg (fun g : GL (Fin 7) (ReeField n) =>
        (g : Matrix (Fin 7) (Fin 7) (ReeField n)) 0 6) heq
      simp only [klmSigmaGL_val] at hh
      change klmSigmaMatrix n a b c 0 6 = klmWildMatrixHom n p 0 6 at hh
      exact hh ▸ hz
    have habc : ¬ (a = 0 ∧ b = 0 ∧ c = 0) :=
      fun h => hN ((klmSigmaMatrix_corner_eq_zero_iff n a b c).mpr h)
    rw [← heq]
    exact Or.inr (matrixWeyl_sigma_mem_big n a b c habc)

/-- The concrete matrix group is exhausted by the two disjoint Bruhat cells. -/
theorem matrixGroup_eq_bruhatCells (n : ℕ) :
    (ReeMatrixGroup n : Set (GL (Fin 7) (ReeField n))) = matrixBruhatCells n :=
  matrixGroup_eq_cells_of_wild n (matrixWeyl_wild_mem_cells n)

theorem matrixGroup_bruhat (n : ℕ) :
    (ReeMatrixGroup n : Set (GL (Fin 7) (ReeField n))) =
      matrixBorelCell n ∪ matrixBigCell n ∧
      Disjoint (matrixBorelCell n) (matrixBigCell n) :=
  ⟨matrixGroup_eq_bruhatCells n,matrixBorelCell_disjoint_bigCell n⟩

/-- The order is proved from the generators. -/
theorem matrixGroup_card (n : ℕ) : Nat.card (ReeMatrixGroup n) = reeOrder n := by
  change (ReeMatrixGroup n : Set (GL (Fin 7) (ReeField n))).ncard = _
  rw [matrixGroup_eq_bruhatCells]
  exact matrixBruhatCells_card n

end Ree
