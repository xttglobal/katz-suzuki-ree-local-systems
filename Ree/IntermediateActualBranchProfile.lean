/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateActualTameBranchIndex

/-! A parameter-only profile of the full differential branch image of
the original intermediate scheme, including n=0 and every fiber. The
image agrees with that of the original global different ideal sheaf. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry TopologicalSpace

def reeIntermediateDifferentIdealBranchLocus (n : ℕ) : Set (gluedBaseScheme n) :=
  (reeIntermediateCurve n) '' {y | reeIntermediateDifferentIdealSheafLength n y ≠ 0}

theorem reeIntermediateDifferentIdealBranchLocus_eq (n : ℕ) :
    reeIntermediateDifferentIdealBranchLocus n = reeIntermediateDifferentialBranchLocus n := by
  apply congrArg (fun S => (reeIntermediateCurve n) '' S)
  ext y
  have he := (reeIntermediateDifferentIdealSheafLength_eq_native n y).trans
    (reeIntermediateNativeDifferentLength_eq_stalk n y)
  simp only [Set.mem_setOf_eq, he]

theorem reeIntermediate_positive_actual_branch_profile {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : gluedBaseScheme n, b ≠ reeQuotientCurve n (markedPoint n) ∧
      reeIntermediateDifferentIdealBranchLocus n = {reeQuotientCurve n (markedPoint n), b} ∧
      (∀ z : ReeIntermediateClosedFiber n b,
        Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) z.val = e n ∧
        reeIntermediateDifferentIdealSheafLength n z.val = ((e n - 1 : ℕ) : ℕ∞)) ∧
      Nat.card (ReeIntermediateClosedFiber n b) = (q n + 1) * a n ∧
      reeIntermediateActualFiberDifferentSum n b = (intermediateResidualDifferent n : ℕ∞) := by
  obtain ⟨b, hbm, hbranch⟩ := reeIntermediate_positive_differential_branch_locus hn
  have hb : b ∈ reeIntermediateDifferentialBranchLocus n := hbranch ▸ (by simp)
  refine ⟨b, hbm, (reeIntermediateDifferentIdealBranchLocus_eq n).trans hbranch,
    fun z => ?_, reeIntermediate_offMarked_branch_fiber_card n b hb hbm,
    reeIntermediate_offMarked_branch_different_sum n b hb hbm⟩
  have hi := reeIntermediate_offMarked_branch_fiber_index n b hb hbm z
  exact ⟨hi, (reeIntermediateOffMarked_different_ideal_sheaf_length n z.val
    (reeIntermediateClosedFiber_nonGeneric n b
      (reeIntermediateDifferentialBranchLocus_nonGeneric n b hb) z)
    (z.property.trans_ne hbm)).trans
      (congrArg (fun i : ℕ => ((i - 1 : ℕ) : ℕ∞)) hi)⟩

theorem reeIntermediate_zero_actual_offMarked_index_one (y : gluedBaseScheme 0)
    (hy : y ≠ genericPoint (gluedBaseScheme 0))
    (hx : reeIntermediateCurve 0 y ≠ reeQuotientCurve 0 (markedPoint 0)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve 0) y = 1 := by
  apply (reeIntermediateOffMarked_stalk_length_zero_iff_index_one 0 y hy hx).mp
  by_contra hlen
  exact hx (reeIntermediate_zero_no_offMarked_differential_branch _ ⟨y, hlen, rfl⟩)

end Ree.RationalEquationField
