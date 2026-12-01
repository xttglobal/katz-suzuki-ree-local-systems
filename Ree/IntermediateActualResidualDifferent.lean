/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteSupportPointSplit
public import Ree.IntermediateActualFiberReindex
public import Ree.MarkedActualFiberDifferentSum
public import Ree.IntermediateResidualDifferentArithmetic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The sum over every quotient fiber except the original marked image
is the proved residual expression; generic targets are excluded from the
original differential branch image. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry TopologicalSpace
open scoped Classical BigOperators

def reeIntermediateActualResidualDifferentSum (n : ℕ) : ℕ∞ :=
  ∑' b : {b : gluedBaseScheme n // b ≠ reeQuotientCurve n (markedPoint n)},
    reeIntermediateActualFiberDifferentSum n b.val

theorem reeIntermediateActualFiberDifferentSum_support_finite (n : ℕ) :
    Function.HasFiniteSupport (reeIntermediateActualFiberDifferentSum n) :=
  (reeIntermediateDifferentialBranchLocus_finite n).subset (fun b hb => by
    by_contra hn
    exact hb (reeIntermediateActualFiberDifferentSum_zero_off_branch n b hn))

theorem reeIntermediateActualResidualDifferent_summable (n : ℕ) :
    Summable (fun b : {b : gluedBaseScheme n // b ≠ reeQuotientCurve n (markedPoint n)} =>
      reeIntermediateActualFiberDifferentSum n b.val) :=
  summable_of_hasFiniteSupport
    (Set.Finite.preimage Subtype.val_injective.injOn
      (reeIntermediateActualFiberDifferentSum_support_finite n))

theorem reeIntermediateActualResidualDifferentSum_eq (n : ℕ) :
    reeIntermediateActualResidualDifferentSum n = (intermediateResidualDifferent n : ℕ∞) := by
  let S := (reeIntermediateActualFiberDifferentSum_support_finite n).toFinset
  have hz : ∀ b ∉ S, reeIntermediateActualFiberDifferentSum n b = 0 := by
    intro b hb
    by_contra hw
    exact hb (by simpa [S] using hw)
  have hs := Ladic.finiteSupportSum_point_split (reeIntermediateActualFiberDifferentSum n) S hz
    (reeQuotientCurve n (markedPoint n))
  rw [reeMarkedIntermediate_actual_fiber_different_sum,
    reeIntermediateActualDifferentSum_fiberwise_eq] at hs
  have ha : (intermediateWildDifferentExponent n : ℕ∞) +
      (intermediateResidualDifferent n : ℕ∞) = ((2 * q n ^ 3 : ℕ) : ℕ∞) := by
    rw [← Nat.cast_add, Nat.add_comm, intermediateResidualDifferent_add_wild]
  exact ENat.add_right_injective_of_ne_top (ENat.coe_ne_top _) (hs.trans ha.symm)

theorem reeIntermediateDifferentialBranchLocus_nonGeneric (n : ℕ) (b : gluedBaseScheme n)
    (hb : b ∈ reeIntermediateDifferentialBranchLocus n) :
    b ≠ genericPoint (gluedBaseScheme n) := by
  obtain ⟨y, hy, hf⟩ := hb
  intro hg
  have he := reeIntermediateCurve_eq_generic_of_map_eq_generic n y (hf.trans hg)
  exact hy ((congrArg (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) he).trans
    (reeIntermediateCurve_generic_differential_length_zero n))

end Ree.RationalEquationField
