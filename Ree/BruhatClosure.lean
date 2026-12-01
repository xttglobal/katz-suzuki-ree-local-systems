/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatCellCard

@[expose] public noncomputable section

/-! # The group-theoretic reduction of Bruhat exhaustion

The only matrix input is Weyl conjugation of a wild element. The explicit
factorization supplies that input separately.
-/

namespace Ree

open Matrix

theorem matrixBorel_mul_big (n : ℕ) {x y : GL (Fin 7) (ReeField n)}
    (hx : x ∈ matrixBorelCell n) (hy : y ∈ matrixBigCell n) :
    x*y ∈ matrixBigCell n := by
  obtain ⟨b,rfl⟩ := hx
  rw [matrixBigCell_eq_doubleCoset] at hy ⊢
  obtain ⟨a,c,rfl⟩ := hy
  exact ⟨b*a,c,by simp only [map_mul, mul_assoc]⟩

theorem matrixBig_mul_borel (n : ℕ) {x y : GL (Fin 7) (ReeField n)}
    (hx : x ∈ matrixBigCell n) (hy : y ∈ matrixBorelCell n) :
    x*y ∈ matrixBigCell n := by
  obtain ⟨c,rfl⟩ := hy
  rw [matrixBigCell_eq_doubleCoset] at hx ⊢
  obtain ⟨a,b,rfl⟩ := hx
  exact ⟨a,b*c,by simp only [map_mul, mul_assoc]⟩

theorem matrixBorel_mul_cells (n : ℕ) {x y : GL (Fin 7) (ReeField n)}
    (hx : x ∈ matrixBorelCell n) (hy : y ∈ matrixBruhatCells n) :
    x*y ∈ matrixBruhatCells n := by
  rcases hy with hy | hy
  · exact Or.inl ((klmBorelGL n).range.mul_mem hx hy)
  · exact Or.inr (matrixBorel_mul_big n hx hy)

theorem matrixCells_mul_borel (n : ℕ) {x y : GL (Fin 7) (ReeField n)}
    (hx : x ∈ matrixBruhatCells n) (hy : y ∈ matrixBorelCell n) :
    x*y ∈ matrixBruhatCells n := by
  rcases hx with hx | hx
  · exact Or.inl ((klmBorelGL n).range.mul_mem hx hy)
  · exact Or.inr (matrixBig_mul_borel n hx hy)

theorem matrixWeyl_borel_conjugation (n : ℕ)
    (hw : ∀ p : ThreeGroup n (ReeField n),
      reeWeylGL n * klmWildGL n p * reeWeylGL n ∈ matrixBruhatCells n)
    {x : GL (Fin 7) (ReeField n)} (hx : x ∈ matrixBorelCell n) :
    reeWeylGL n * x * reeWeylGL n ∈ matrixBruhatCells n := by
  obtain ⟨b,rfl⟩ := hx
  rw [klmBorelGL_apply]
  have heq : reeWeylGL n * (klmWildGL n b.left * klmTameGL n b.right) * reeWeylGL n =
      (reeWeylGL n * klmWildGL n b.left * reeWeylGL n) * klmTameGL n b.right⁻¹ := by
    calc
      _ = reeWeylGL n * klmWildGL n b.left * (klmTameGL n b.right * reeWeylGL n) := by
        simp only [mul_assoc]
      _ = _ := by rw [klmTame_weyl]; simp only [mul_assoc]
  rw [heq]
  exact matrixCells_mul_borel n (hw b.left) ⟨borelTame n b.right⁻¹,klmBorelGL_tame n _⟩

theorem matrixBruhatCells_mul (n : ℕ)
    (hw : ∀ p : ThreeGroup n (ReeField n),
      reeWeylGL n * klmWildGL n p * reeWeylGL n ∈ matrixBruhatCells n)
    {x y : GL (Fin 7) (ReeField n)}
    (hx : x ∈ matrixBruhatCells n) (hy : y ∈ matrixBruhatCells n) :
    x*y ∈ matrixBruhatCells n := by
  rcases hx with hx | hx
  · exact matrixBorel_mul_cells n hx hy
  rcases hy with hy | hy
  · exact Or.inr (matrixBig_mul_borel n hx hy)
  rw [matrixBigCell_eq_doubleCoset] at hx hy
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  have hh := matrixWeyl_borel_conjugation n hw
    (x := klmBorelGL n (b*c)) ⟨b*c,rfl⟩
  have hr := matrixCells_mul_borel n
    (matrixBorel_mul_cells n (x := klmBorelGL n a) ⟨a,rfl⟩ hh)
    (y := klmBorelGL n d) ⟨d,rfl⟩
  simpa only [map_mul, mul_assoc] using hr

theorem matrixBruhatCells_inv (n : ℕ) {x : GL (Fin 7) (ReeField n)}
    (hx : x ∈ matrixBruhatCells n) : x⁻¹ ∈ matrixBruhatCells n := by
  rcases hx with hx | hx
  · exact Or.inl ((klmBorelGL n).range.inv_mem hx)
  apply Or.inr
  rw [matrixBigCell_eq_doubleCoset] at hx ⊢
  obtain ⟨a,b,rfl⟩ := hx
  have hw : (reeWeylGL n)⁻¹ = reeWeylGL n := by
    apply inv_eq_of_mul_eq_one_left
    exact reeWeylGL_sq n
  exact ⟨b⁻¹,a⁻¹,by simp only [_root_.mul_inv_rev, map_inv, hw, mul_assoc]⟩

/-- Exhaustion follows from the single explicit wild-conjugation calculation. -/
theorem matrixGroup_eq_cells_of_wild (n : ℕ)
    (hw : ∀ p : ThreeGroup n (ReeField n),
      reeWeylGL n * klmWildGL n p * reeWeylGL n ∈ matrixBruhatCells n) :
    (ReeMatrixGroup n : Set (GL (Fin 7) (ReeField n))) = matrixBruhatCells n := by
  let H : Subgroup (GL (Fin 7) (ReeField n)) := {
    carrier := matrixBruhatCells n
    one_mem' := Or.inl ((klmBorelGL n).range.one_mem)
    mul_mem' := matrixBruhatCells_mul n hw
    inv_mem' := matrixBruhatCells_inv n }
  apply Set.Subset.antisymm _ (matrixBruhatCells_subset_group n)
  have hh : ReeMatrixGroup n ≤ H := by
    refine Subgroup.closure_le _ |>.2 ?_
    rintro g (⟨b,rfl⟩ | rfl)
    · exact Or.inl ⟨b,rfl⟩
    · apply Or.inr
      rw [matrixBigCell_eq_doubleCoset]
      exact ⟨1,1,by simp only [map_one, one_mul, mul_one]⟩
  exact hh

end Ree
