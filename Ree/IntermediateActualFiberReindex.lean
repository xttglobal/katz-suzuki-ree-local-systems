/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteSupportFiberSum
public import Ree.IntermediateActualTotalDifferent
public import Ree.OffMarkedActualBranchContribution

/-! The total different of the original intermediate curve is reindexed
by all whole quotient fibers, with the original coefficients. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Classical BigOperators

theorem reeIntermediateActualDifferentSum_fiberwise (n : ℕ) :
    (∑' b : gluedBaseScheme n, reeIntermediateActualFiberDifferentSum n b) =
      reeIntermediateActualTotalDifferent n :=
  Ladic.finiteSupportFiberSum_total (reeIntermediateCurve n)
    (reeIntermediateDifferentIdealSheafLength n) (reeIntermediateActualDifferentSupport n)
    (reeIntermediateActualDifferentSupport_zero_off n)

theorem reeIntermediateActualDifferentSum_fiberwise_eq (n : ℕ) :
    (∑' b : gluedBaseScheme n, reeIntermediateActualFiberDifferentSum n b) =
      ((2 * q n ^ 3 : ℕ) : ℕ∞) :=
  (reeIntermediateActualDifferentSum_fiberwise n).trans (reeIntermediateActualTotalDifferent_eq n)

theorem reeIntermediateActualFiberDifferentSum_zero_off_branch (n : ℕ)
    (b : gluedBaseScheme n) (hb : b ∉ reeIntermediateDifferentialBranchLocus n) :
    reeIntermediateActualFiberDifferentSum n b = 0 := by
  have hz : ∀ z : ReeIntermediateClosedFiber n b,
      reeIntermediateDifferentIdealSheafLength n z.val = 0 := by
    intro z
    have hs : Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) z.val = 0 := by
      by_contra hs
      exact hb ⟨z.val, hs, z.property⟩
    exact (reeIntermediateDifferentIdealSheafLength_eq_native n z.val).trans
      ((reeIntermediateNativeDifferentLength_eq_stalk n z.val).trans hs)
  simp only [reeIntermediateActualFiberDifferentSum, hz, tsum_zero]

end Ree.RationalEquationField
