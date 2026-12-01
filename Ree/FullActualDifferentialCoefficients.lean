/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullMarkedActualFiberDifferent

/-! Complete coefficient profiles for the original full quotient on all
source points, including the exceptional parameter zero. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem reeQuotientCurve_same_fiber_differential_length (n : ℕ)
    (x y : gluedScheme n) (hxy : reeQuotientCurve n y = reeQuotientCurve n x) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) y =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x := by
  obtain ⟨g, hg⟩ := reeQuotientCurve_same_fiber_exists_action n x y hxy
  rw [← hg]
  exact reeQuotientCurve_differential_length_action n g x

theorem reeFullQuotient_differential_support_eq_branch_preimage (n : ℕ) :
    {x : gluedScheme n | Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x ≠ 0} =
      reeQuotientCurve n ⁻¹' reeFullDifferentialBranchLocus n := by
  ext x
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩ hz
    exact hy ((reeQuotientCurve_same_fiber_differential_length n x y he).trans hz)

theorem reeFull_positive_actual_differential_coefficients {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : gluedBaseScheme n, b ≠ reeQuotientCurve n (markedPoint n) ∧
      reeFullDifferentialBranchLocus n = {reeQuotientCurve n (markedPoint n), b} ∧
      ∀ x : gluedScheme n, Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x =
        if reeQuotientCurve n x = reeQuotientCurve n (markedPoint n) then
          (markedDifferentExponent n : ℕ∞)
        else if reeQuotientCurve n x = b then ((e n - 1 : ℕ) : ℕ∞) else 0 := by
  obtain ⟨b, hbm, hbranch, hcoeff, hzero, _⟩ := reeFull_positive_actual_tame_profile hn
  refine ⟨b, hbm, hbranch, ?_⟩
  intro x
  by_cases hm : reeQuotientCurve n x = reeQuotientCurve n (markedPoint n)
  · simp only [hm, if_pos]
    exact reeFullMarkedFiber_differential_length n x hm
  · by_cases hb : reeQuotientCurve n x = b
    · rw [if_neg hm, if_pos hb]
      exact (hcoeff x hb).2
    · simp only [hm, hb, if_false]
      exact hzero x hm hb

theorem reeFull_zero_actual_differential_coefficients (x : gluedScheme 0) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve 0) x =
      if reeQuotientCurve 0 x = reeQuotientCurve 0 (markedPoint 0) then
        (markedDifferentExponent 0 : ℕ∞) else 0 := by
  by_cases hm : reeQuotientCurve 0 x = reeQuotientCurve 0 (markedPoint 0)
  · rw [if_pos hm]
    exact reeFullMarkedFiber_differential_length 0 x hm
  · rw [if_neg hm]
    exact reeFullQuotient_zero_offMarked_differential_zero x hm

end Ree.RationalEquationField
