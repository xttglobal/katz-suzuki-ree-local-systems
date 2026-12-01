/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixEntries

@[expose] public noncomputable section

/-! # The two candidate Bruhat cells and their unique parameters

The big cell is exactly B w B and has unique U × B parameters.
-/

namespace Ree

open Matrix

def matrixBorelCell (n : ℕ) : Set (GL (Fin 7) (ReeField n)) := (klmBorelGL n).range

noncomputable def matrixBigParam (n : ℕ)
    (p : ThreeGroup n (ReeField n) × BorelGroup n) : GL (Fin 7) (ReeField n) :=
  klmWildGL n p.1 * reeWeylGL n * klmBorelGL n p.2

def matrixBigCell (n : ℕ) : Set (GL (Fin 7) (ReeField n)) := Set.range (matrixBigParam n)

def matrixBruhatCells (n : ℕ) : Set (GL (Fin 7) (ReeField n)) :=
  matrixBorelCell n ∪ matrixBigCell n

@[simp] theorem klmBorelGL_wild (n : ℕ) (p : ThreeGroup n (ReeField n)) :
    klmBorelGL n (borelWild n p) = klmWildGL n p := by
  simp [klmBorelGL_apply, borelWild]

@[simp] theorem klmBorelGL_tame (n : ℕ) (z : (ReeField n)ˣ) :
    klmBorelGL n (borelTame n z) = klmTameGL n z := by
  simp [klmBorelGL_apply, borelTame]

theorem klmWild_mem_matrixBorelCell (n : ℕ) (p : ThreeGroup n (ReeField n)) :
    klmWildGL n p ∈ matrixBorelCell n := ⟨borelWild n p, klmBorelGL_wild n p⟩

theorem klmTame_weyl (n : ℕ) (z : (ReeField n)ˣ) :
    klmTameGL n z * reeWeylGL n = reeWeylGL n * klmTameGL n z⁻¹ := by
  have hh := reeWeyl_torus_conjugation n (thetaUnit n (thetaUnit n z))
  have hh' := congrArg (fun g => reeWeylGL n * g) hh
  simpa [klmTameGL, ← mul_assoc] using hh'

theorem matrixBigCell_eq_doubleCoset (n : ℕ) :
    matrixBigCell n = {g | ∃ a b : BorelGroup n,
      g = klmBorelGL n a * reeWeylGL n * klmBorelGL n b} := by
  ext g
  constructor
  · rintro ⟨⟨p,b⟩,rfl⟩
    exact ⟨borelWild n p,b,by simp only [matrixBigParam, klmBorelGL_wild]⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨(a.left,borelTame n a.right⁻¹*b),?_⟩
    simp only [matrixBigParam, map_mul, klmBorelGL_tame]
    rw [klmBorelGL_apply n a]
    calc
      _ = klmWildGL n a.left * (reeWeylGL n * klmTameGL n a.right⁻¹) * klmBorelGL n b := by
        simp only [mul_assoc]
      _ = klmWildGL n a.left * (klmTameGL n a.right * reeWeylGL n) * klmBorelGL n b := by
        rw [← klmTame_weyl]
      _ = _ := by simp only [mul_assoc]

theorem matrixBorelCell_disjoint_bigCell (n : ℕ) :
    Disjoint (matrixBorelCell n) (matrixBigCell n) := by
  rw [Set.disjoint_left]
  rintro g hg ⟨⟨p,b⟩,rfl⟩
  have hp := klmWild_mem_matrixBorelCell n p
  have hb : klmBorelGL n b ∈ (klmBorelGL n).range := ⟨b,rfl⟩
  have hh := (klmBorelGL n).range.mul_mem
    ((klmBorelGL n).range.mul_mem ((klmBorelGL n).range.inv_mem hp) hg)
    ((klmBorelGL n).range.inv_mem hb)
  apply reeWeyl_not_borel_range n
  simpa [matrixBigParam, mul_assoc] using hh

theorem matrixBigParam_injective (n : ℕ) : Function.Injective (matrixBigParam n) := by
  rintro ⟨p,b⟩ ⟨p',b'⟩ heq
  change klmWildGL n p * reeWeylGL n * klmBorelGL n b =
    klmWildGL n p' * reeWeylGL n * klmBorelGL n b' at heq
  have hh := congrArg (fun g => (klmWildGL n p')⁻¹ * g * (klmBorelGL n b)⁻¹) heq
  have hc : reeWeylGL n * klmWildGL n (p'⁻¹*p) * reeWeylGL n =
      klmBorelGL n (b'*b⁻¹) := by
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] at hh
    calc
      reeWeylGL n * klmWildGL n (p'⁻¹*p) * reeWeylGL n =
        reeWeylGL n * ((klmWildGL n p')⁻¹ * (klmWildGL n p * reeWeylGL n)) := by
          simp [mul_assoc]
      _ = reeWeylGL n * (reeWeylGL n * (klmBorelGL n b' * (klmBorelGL n b)⁻¹)) := by
          rw [hh]
      _ = klmBorelGL n (b'*b⁻¹) := by
        simp only [← mul_assoc, reeWeylGL_sq, one_mul, map_mul, map_inv]
  have hp : p'⁻¹*p = 1 := (reeWeyl_wild_mem_borel_iff n _).mp ⟨_,hc.symm⟩
  have hpp : p = p' := (inv_mul_eq_one.mp hp).symm
  apply Prod.ext hpp
  apply klmBorelGL_injective n
  rw [hpp] at heq
  exact mul_left_cancel heq

theorem klmBorel_mem_matrixGroup (n : ℕ) (b : BorelGroup n) :
    klmBorelGL n b ∈ ReeMatrixGroup n := Subgroup.subset_closure (Or.inl ⟨b,rfl⟩)

theorem matrixBruhatCells_subset_group (n : ℕ) :
    matrixBruhatCells n ⊆ (ReeMatrixGroup n : Set _) := by
  rintro g (⟨b,rfl⟩ | ⟨⟨p,b⟩,rfl⟩)
  · exact klmBorel_mem_matrixGroup n b
  · have hp : klmWildGL n p ∈ ReeMatrixGroup n := by
      simpa only [klmBorelGL_wild] using klmBorel_mem_matrixGroup n (borelWild n p)
    exact (ReeMatrixGroup n).mul_mem
      ((ReeMatrixGroup n).mul_mem hp (reeWeyl_mem n)) (klmBorel_mem_matrixGroup n b)

end Ree
