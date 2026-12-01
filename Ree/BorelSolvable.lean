/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixBorelMaximal
public import Mathlib.GroupTheory.Solvable

@[expose] public noncomputable section

/-! # Solvability of the Ree Borel -/

namespace Ree

open ThreeGroup

theorem threeGroup_isSolvable (n : ℕ) : IsSolvable (ThreeGroup n (ReeField n)) := by
  letI : IsSolvable (Qsub n (ReeField n)) := isSolvable_of_comm (by
    intro x y
    exact Subtype.ext (Qsub_mul_comm (mem_Qsub.mp x.property) (mem_Qsub.mp y.property)))
  apply solvable_of_ker_le_range (Qsub n (ReeField n)).subtype (projA (n := n))
  intro x hx
  exact ⟨⟨x,hx⟩,rfl⟩

theorem borelGroup_isSolvable (n : ℕ) : IsSolvable (BorelGroup n) := by
  letI := threeGroup_isSolvable n
  apply solvable_of_ker_le_range (borelWild n) SemidirectProduct.rightHom
  rw [borelWild, SemidirectProduct.range_inl_eq_ker_rightHom]

/-- Solvability transfers to the Borel subgroup of the concrete matrix group. -/
theorem matrixBorelSub_isSolvable (n : ℕ) : IsSolvable (matrixBorelSub n) := by
  letI := borelGroup_isSolvable n
  let f : BorelGroup n →* matrixBorelSub n :=
    (matrixGroupBorel n).codRestrict (matrixBorelSub n) (fun b => ⟨b,rfl⟩)
  apply solvable_of_surjective (f := f)
  rintro ⟨⟨x,hx⟩,b,hb⟩
  refine ⟨b,?_⟩
  apply Subtype.ext
  exact Subtype.ext hb

end Ree
