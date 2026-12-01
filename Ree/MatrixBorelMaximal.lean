/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatDecomposition

@[expose] public noncomputable section

/-! # Maximality of the Borel in the concrete Ree matrix group -/

namespace Ree

open Matrix

theorem matrixGroup_eq_of_borel_lt (n : ℕ)
    {K : Subgroup (GL (Fin 7) (ReeField n))}
    (hK : K ≤ ReeMatrixGroup n) (hB : (klmBorelGL n).range ≤ K)
    {x : GL (Fin 7) (ReeField n)} (hxK : x ∈ K) (hxB : x ∉ matrixBorelCell n) :
    K = ReeMatrixGroup n := by
  apply le_antisymm hK
  have hxG : x ∈ (ReeMatrixGroup n : Set _) := hK hxK
  rw [matrixGroup_eq_bruhatCells] at hxG
  rcases hxG with hx | hx
  · exact False.elim (hxB hx)
  rw [matrixBigCell_eq_doubleCoset] at hx
  obtain ⟨a,b,rfl⟩ := hx
  have hw : reeWeylGL n ∈ K := by
    have hh := K.mul_mem
      (K.mul_mem (K.inv_mem (hB ⟨a,rfl⟩)) hxK) (K.inv_mem (hB ⟨b,rfl⟩))
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using hh
  apply Subgroup.closure_le _ |>.2
  rintro y (⟨b,rfl⟩ | rfl)
  · exact hB ⟨b,rfl⟩
  · exact hw

noncomputable def matrixBorelSub (n : ℕ) : Subgroup (ReeMatrixGroup n) :=
  (klmBorelGL n).range.subgroupOf (ReeMatrixGroup n)

theorem reeWeylGL_inv (n : ℕ) : (reeWeylGL n)⁻¹ = reeWeylGL n :=
  inv_eq_of_mul_eq_one_left (reeWeylGL_sq n)

theorem matrixGroup_nontrivial (n : ℕ) : Nontrivial (ReeMatrixGroup n) := by
  refine ⟨⟨⟨reeWeylGL n,reeWeyl_mem n⟩,1,?_⟩⟩
  intro heq
  have hh := congrArg Subtype.val heq
  change reeWeylGL n = 1 at hh
  apply reeWeyl_not_borel_range n
  rw [hh]
  exact (klmBorelGL n).range.one_mem

end Ree
