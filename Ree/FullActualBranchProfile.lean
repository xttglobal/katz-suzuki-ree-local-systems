/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullActualDifferentialBranch

/-! Parameter-only branch and inertia profile of the original full Ree quotient.
The branch is defined from the original stalk differentials. All source lifts,
closed residue points and contracted ideals are constructed. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem reeFullDifferentialBranchLocus_eq_intermediate_different_ideal (n : ℕ) :
    reeFullDifferentialBranchLocus n = reeIntermediateDifferentIdealBranchLocus n :=
  (reeFullDifferentialBranchLocus_eq_intermediate n).trans
    (reeIntermediateDifferentIdealBranchLocus_eq n).symm

theorem reeFullGeometricInertia_order_one_iff_off_full_branch (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (reeGeometricStabilizer n p) = 1 ↔
      reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ∉ reeFullDifferentialBranchLocus n := by
  rw [reeFullDifferentialBranchLocus_eq_intermediate]
  exact reeFullGeometricInertia_order_one_iff_off_branch n p hb hx

theorem reeFullGeometricInertia_eq_bot_off_full_branch (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n))
    (hbranch : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ∉ reeFullDifferentialBranchLocus n) :
    reeGeometricStabilizer n p = ⊥ :=
  Subgroup.card_eq_one.mp ((reeFullGeometricInertia_order_one_iff_off_full_branch n p hb hx).mpr hbranch)

theorem reeFullQuotient_offMarked_full_branch_index (n : ℕ) (x : gluedScheme n)
    (hb : reeQuotientCurve n x ∈ reeFullDifferentialBranchLocus n)
    (hx : reeQuotientCurve n x ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) x = e n := by
  apply reeFullQuotient_offMarked_actual_branch_index n x _ hx
  exact (reeFullDifferentialBranchLocus_eq_intermediate n) ▸ hb

theorem reeFullQuotient_zero_offMarked_differential_zero (x : gluedScheme 0)
    (hx : reeQuotientCurve 0 x ≠ reeQuotientCurve 0 (markedPoint 0)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve 0) x = 0 := by
  by_contra hlen
  have hb : reeQuotientCurve 0 x ∈ reeFullDifferentialBranchLocus 0 := ⟨x, hlen, rfl⟩
  rw [reeFull_zero_differential_branch_locus] at hb
  exact hx hb

theorem reeFull_positive_actual_branch_profile {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : gluedBaseScheme n, b ≠ reeQuotientCurve n (markedPoint n) ∧
      reeFullDifferentialBranchLocus n = {reeQuotientCurve n (markedPoint n), b} ∧
      (∀ x : gluedScheme n, reeQuotientCurve n x = b →
        Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) x = e n) ∧
      ∀ (K : Type) [Field K] (p : Spec (.of K) ⟶ gluedScheme n),
        reeQuotientCurve n (p (IsLocalRing.closedPoint K)) = b →
        IsCyclic (reeGeometricStabilizer n p) ∧
          Nat.card (reeGeometricStabilizer n p) = e n ∧
          (Nat.card (reeGeometricStabilizer n p)).Coprime 3 := by
  obtain ⟨b, hbm, hbranch⟩ := reeFull_positive_differential_branch_locus hn
  have hb : b ∈ reeFullDifferentialBranchLocus n := hbranch ▸ (by simp)
  refine ⟨b, hbm, hbranch, ?_, ?_⟩
  · intro x hx
    exact reeFullQuotient_offMarked_full_branch_index n x (hx ▸ hb) (hx.trans_ne hbm)
  · intro K _ p hp
    have hx := hp.trans_ne hbm
    have hi := reeFullGeometricInertia_offMarked_branch_order n p
      ((reeFullDifferentialBranchLocus_eq_intermediate n) ▸ (hp ▸ hb)) hx
    exact ⟨reeGeometricStabilizer_isCyclic n p hx, hi,
      reeGeometricStabilizer_coprime_three n p hx⟩

end Ree.RationalEquationField
