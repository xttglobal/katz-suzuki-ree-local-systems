/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateActualBranchCount

/-! The original unique off-marked differential branch has intrinsic
index e=q-3h+1 at every point of its whole source fiber. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Classical BigOperators

theorem reeIntermediate_offMarked_branch_different_sum (n : ℕ) (b : gluedBaseScheme n)
    (hb : b ∈ reeIntermediateDifferentialBranchLocus n)
    (hbm : b ≠ reeQuotientCurve n (markedPoint n)) :
    reeIntermediateActualFiberDifferentSum n b = (intermediateResidualDifferent n : ℕ∞) := by
  let B : {b : gluedBaseScheme n // b ≠ reeQuotientCurve n (markedPoint n)} := ⟨b, hbm⟩
  have hz : ∀ C : {b : gluedBaseScheme n // b ≠ reeQuotientCurve n (markedPoint n)},
      C ≠ B → reeIntermediateActualFiberDifferentSum n C.val = 0 := by
    intro C hC
    apply reeIntermediateActualFiberDifferentSum_zero_off_branch
    intro hc
    exact hC (Subtype.ext (reeIntermediate_offMarked_differential_branch_unique n C.val b hc hb C.property hbm))
  have hs : reeIntermediateActualResidualDifferentSum n = reeIntermediateActualFiberDifferentSum n b := by
    rw [reeIntermediateActualResidualDifferentSum,
      tsum_eq_sum (s := {B}) (fun C hC => hz C (by simpa using hC)), Finset.sum_singleton]
  exact hs.symm.trans (reeIntermediateActualResidualDifferentSum_eq n)

theorem reeIntermediate_offMarked_branch_fiber_index (n : ℕ) (b : gluedBaseScheme n)
    (hb : b ∈ reeIntermediateDifferentialBranchLocus n)
    (hbm : b ≠ reeQuotientCurve n (markedPoint n))
    (z : ReeIntermediateClosedFiber n b) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) z.val = e n := by
  obtain ⟨i, hi, _, _, _, hu, hdeg, hsum, _⟩ :=
    reeIntermediateCurve_offMarked_actual_fiber_different_profile n b
      (reeIntermediateDifferentialBranchLocus_nonGeneric n b hb) hbm
  let m := Nat.card (ReeIntermediateClosedFiber n b)
  let L := (q n + 1) * a n
  have hres : m * (i - 1) = intermediateResidualDifferent n :=
    Nat.cast_injective (hsum.symm.trans (reeIntermediate_offMarked_branch_different_sum n b hb hbm))
  have hm : intermediateResidualDifferent n + m = q n ^ 3 + 1 := by
    rw [← hres]
    calc
      _ = m * ((i - 1) + 1) := by ring
      _ = m * i := by rw [Nat.sub_add_cancel hi]
      _ = _ := hdeg
  have hL : intermediateResidualDifferent n + L = q n ^ 3 + 1 := by
    unfold intermediateResidualDifferent L
    calc
      _ = (q n + 1) * a n * ((e n - 1) + 1) := by ring
      _ = (q n + 1) * a n * e n := by rw [Nat.sub_add_cancel (e_pos n)]
      _ = _ := intermediateDegree_factor n
  have hme : m = L := by omega
  have hmp : 0 < m := by
    by_contra hn
    have hm0 : m = 0 := by omega
    change m * i = q n ^ 3 + 1 at hdeg
    rw [hm0, zero_mul] at hdeg
    omega
  have hid : i = e n := Nat.eq_of_mul_eq_mul_left hmp
    (hdeg.trans ((congrArg (fun l : ℕ => l * e n) hme).trans (intermediateDegree_factor n)).symm)
  exact (hu z).trans hid

theorem reeIntermediate_offMarked_branch_fiber_card (n : ℕ) (b : gluedBaseScheme n)
    (hb : b ∈ reeIntermediateDifferentialBranchLocus n)
    (hbm : b ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeIntermediateClosedFiber n b) = (q n + 1) * a n := by
  obtain ⟨z, hz⟩ := (reeIntermediateCurve n).surjective b
  have hidx := reeIntermediate_offMarked_branch_fiber_index n b hb hbm ⟨z, hz⟩
  have hdeg := reeIntermediateCurve_offMarked_fiber_card_mul_index n z
    (reeIntermediateClosedFiber_nonGeneric n b
      (reeIntermediateDifferentialBranchLocus_nonGeneric n b hb) ⟨z, hz⟩)
    (hz.trans_ne hbm)
  rw [hz, hidx] at hdeg
  exact Nat.eq_of_mul_eq_mul_right (e_pos n) (hdeg.trans (intermediateDegree_factor n).symm)

end Ree.RationalEquationField
