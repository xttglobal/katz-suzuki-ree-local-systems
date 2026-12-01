/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullOffMarkedDifferentialLength
public import Ree.FullActualDifferentialSupport

/-! Exact original full branch coefficients on every source point. Only
the parameter and its positive-case bound enter the final profile. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeFullQuotient_differential_zero_off_full_branch (n : ℕ)
    (x : gluedScheme n)
    (hb : reeQuotientCurve n x ∉ reeFullDifferentialBranchLocus n) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x = 0 := by
  by_contra hlen
  exact hb ⟨x, hlen, rfl⟩

theorem reeFullQuotient_offMarked_differential_length_ne_top (n : ℕ)
    (x : gluedScheme n)
    (hx : reeQuotientCurve n x ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x ≠ ⊤ := by
  by_cases hb : reeQuotientCurve n x ∈ reeFullDifferentialBranchLocus n
  · rw [reeFullQuotient_offMarked_branch_differential_length n x hb hx]
    simp
  · rw [reeFullQuotient_differential_zero_off_full_branch n x hb]
    simp

theorem reeFull_positive_actual_tame_profile {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : gluedBaseScheme n, b ≠ reeQuotientCurve n (markedPoint n) ∧
      reeFullDifferentialBranchLocus n = {reeQuotientCurve n (markedPoint n), b} ∧
      (∀ x : gluedScheme n, reeQuotientCurve n x = b →
        Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) x = e n ∧
        Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x = ((e n - 1 : ℕ) : ℕ∞)) ∧
      (∀ x : gluedScheme n, reeQuotientCurve n x ≠ reeQuotientCurve n (markedPoint n) →
        reeQuotientCurve n x ≠ b →
        Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x = 0) ∧
      ∀ (K : Type) [Field K] (p : Spec (.of K) ⟶ gluedScheme n),
        reeQuotientCurve n (p (IsLocalRing.closedPoint K)) = b →
        IsCyclic (reeGeometricStabilizer n p) ∧
          Nat.card (reeGeometricStabilizer n p) = e n ∧
          (Nat.card (reeGeometricStabilizer n p)).Coprime 3 := by
  obtain ⟨b, hbm, hbranch, hindex, hinertia⟩ := reeFull_positive_actual_branch_profile hn
  have hb : b ∈ reeFullDifferentialBranchLocus n := hbranch ▸ (by simp)
  refine ⟨b, hbm, hbranch, ?_, ?_, hinertia⟩
  · intro x hx
    exact ⟨hindex x hx, reeFullQuotient_offMarked_branch_differential_length n x
      (hx ▸ hb) (hx.trans_ne hbm)⟩
  · intro x hxm hxb
    apply reeFullQuotient_differential_zero_off_full_branch n x
    rw [hbranch]
    simpa using And.intro hxm hxb

end Ree.RationalEquationField
