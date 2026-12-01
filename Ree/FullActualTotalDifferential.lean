/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullActualFiberDegree
public import Ree.FullActualDifferentialCoefficients
public import Ladic.FiniteSupportFiberSum

/-! Sum of the original full quotient stalk differential lengths over
every source scheme point. This does not identify a global trace-dual
different ideal sheaf. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Classical BigOperators

def reeFullActualTotalDifferential (n : ℕ) : ℕ∞ :=
  ∑' x : gluedScheme n, Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x

theorem reeFullActualTotalDifferential_fiberwise (n : ℕ) :
    (∑' b : gluedBaseScheme n, reeFullActualFiberDifferentialSum n b) =
      reeFullActualTotalDifferential n := by
  let S := (reeFullQuotient_differential_support_finite n).toFinset
  have hz : ∀ x ∉ S, Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x = 0 := by
    intro x hx
    by_contra hn
    exact hx ((Set.Finite.mem_toFinset _).mpr hn)
  exact Ladic.finiteSupportFiberSum_total (reeQuotientCurve n)
    (Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)) S hz

theorem reeFullActualFiberDifferentialSum_zero_off_branch (n : ℕ)
    (b : gluedBaseScheme n) (hb : b ∉ reeFullDifferentialBranchLocus n) :
    reeFullActualFiberDifferentialSum n b = 0 := by
  have hz : ∀ z : ReeFullQuotientFiber n b,
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) z.val = 0 :=
    fun z => reeFullQuotient_differential_zero_off_full_branch n z.val
      (by rw [z.property]; exact hb)
  simp only [reeFullActualFiberDifferentialSum, hz, tsum_zero]

theorem reeFull_offMarked_branch_actual_fiber_differential_sum (n : ℕ)
    (b : gluedBaseScheme n) (hb : b ∈ reeFullDifferentialBranchLocus n)
    (hx : b ≠ reeQuotientCurve n (markedPoint n)) :
    reeFullActualFiberDifferentialSum n b =
      ((borelOrder n * intermediateResidualDifferent n : ℕ) : ℕ∞) := by
  letI : Fintype (ReeFullQuotientFiber n b) := Fintype.ofFinite _
  have hlen : ∀ z : ReeFullQuotientFiber n b,
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) z.val = ((e n - 1 : ℕ) : ℕ∞) :=
    fun z => reeFullQuotient_offMarked_branch_differential_length n z.val
      (by rw [z.property]; exact hb) (z.property.trans_ne hx)
  rw [reeFullActualFiberDifferentialSum, tsum_fintype]
  simp only [hlen, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, reeFullQuotient_offMarked_branch_fiber_card n b hb hx,
    ← Nat.cast_mul, intermediateResidualDifferent, mul_assoc]

theorem reeFull_positive_actual_total_differential {n : ℕ} (hn : 1 ≤ n) :
    reeFullActualTotalDifferential n =
      (((q n ^ 3 + 1) * markedDifferentExponent n +
        borelOrder n * intermediateResidualDifferent n : ℕ) : ℕ∞) := by
  obtain ⟨b, hbm, hbranch⟩ := reeFull_positive_differential_branch_locus hn
  have hb : b ∈ reeFullDifferentialBranchLocus n := hbranch ▸ (by simp)
  have hz : ∀ z ∉ ({reeQuotientCurve n (markedPoint n), b} : Finset (gluedBaseScheme n)),
      reeFullActualFiberDifferentialSum n z = 0 := by
    intro z hz
    apply reeFullActualFiberDifferentialSum_zero_off_branch n z
    simpa only [hbranch, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton] using hz
  rw [← reeFullActualTotalDifferential_fiberwise, tsum_eq_sum hz,
    Finset.sum_pair hbm.symm, reeFullMarked_actual_fiber_differential_sum,
    reeFull_offMarked_branch_actual_fiber_differential_sum n b hb hbm, ← Nat.cast_add]

theorem reeFull_zero_actual_total_differential :
    reeFullActualTotalDifferential 0 =
      (((q 0 ^ 3 + 1) * markedDifferentExponent 0 : ℕ) : ℕ∞) := by
  have hz : ∀ z ∉ ({reeQuotientCurve 0 (markedPoint 0)} : Finset (gluedBaseScheme 0)),
      reeFullActualFiberDifferentialSum 0 z = 0 := by
    intro z hz
    apply reeFullActualFiberDifferentialSum_zero_off_branch 0 z
    simpa only [reeFull_zero_differential_branch_locus, Set.mem_singleton_iff,
      Finset.mem_singleton] using hz
  rw [← reeFullActualTotalDifferential_fiberwise, tsum_eq_sum hz,
    Finset.sum_singleton, reeFullMarked_actual_fiber_differential_sum]

theorem reeFullActualTotalDifferential_eq (n : ℕ) :
    reeFullActualTotalDifferential n =
      (((q n ^ 3 + 1) * markedDifferentExponent n +
        borelOrder n * intermediateResidualDifferent n : ℕ) : ℕ∞) := by
  by_cases hn : n = 0
  · subst n
    rw [reeFull_zero_actual_total_differential, intermediateResidualDifferent_zero,
      mul_zero, add_zero]
  · exact reeFull_positive_actual_total_differential (by omega)

theorem reeFullActualTotalDifferential_ne_top (n : ℕ) :
    reeFullActualTotalDifferential n ≠ ⊤ := by
  rw [reeFullActualTotalDifferential_eq]
  exact ENat.coe_ne_top _

end Ree.RationalEquationField
