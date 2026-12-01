/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullGeometricInertiaStalkIndex
public import Ree.NormalizationBothChartsCover
public import Ree.GrossTameCyclicInertia
public import Mathlib.GroupTheory.Index

/-! Chart-independent exact full geometric inertia orders at the
intermediate branch image. Full quotient differential comparison and a
conjugacy identification with a named matrix torus remain separate. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem reeFullPoint_intermediate_nonGeneric (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n)) :
    gluedCoverMap n (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n) := by
  intro he
  exact hb ((congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f (p (IsLocalRing.closedPoint K)))
    (reeIntermediateCurve_factor n)).symm.trans
      ((congrArg (reeIntermediateCurve n) he).trans (reeIntermediateCurve_genericPoint n)))

theorem reeFullGeometricInertia_stalk_index (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (reeGeometricStabilizer n p) = Ladic.schemeStalkRamificationIndex
      (reeIntermediateCurve n) (gluedCoverMap n (p (IsLocalRing.closedPoint K))) := by
  rcases reeQuotientNormalization_fieldPoint_factors n p with ⟨φ, rfl⟩ | ⟨φ, rfl⟩
  · exact reeOrdinaryFullGeometricInertia_stalk_index n φ hb hx
  · exact reeInverseFullGeometricInertia_stalk_index n φ hb hx

theorem reeFullGeometricInertia_offMarked_branch_order (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ∈ reeIntermediateDifferentialBranchLocus n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (reeGeometricStabilizer n p) = e n := by
  have hng := reeIntermediateDifferentialBranchLocus_nonGeneric n _ hb
  refine (reeFullGeometricInertia_stalk_index n p hng hx).trans
    (reeIntermediate_offMarked_branch_fiber_index n _ hb hx ⟨_, ?_⟩)
  exact (congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f (p (IsLocalRing.closedPoint K)))
    (reeIntermediateCurve_factor n))

theorem reeFullGeometricInertia_order_one_off_branch (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n))
    (hbranch : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ∉ reeIntermediateDifferentialBranchLocus n) :
    Nat.card (reeGeometricStabilizer n p) = 1 := by
  refine (reeFullGeometricInertia_stalk_index n p hb hx).trans ?_
  apply (reeIntermediateOffMarked_stalk_length_zero_iff_index_one n _
    (reeFullPoint_intermediate_nonGeneric n p hb)
    (((congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f (p (IsLocalRing.closedPoint K)))
      (reeIntermediateCurve_factor n))).trans_ne hx)).mp
  by_contra hlen
  exact hbranch ⟨_, hlen, (congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f
    (p (IsLocalRing.closedPoint K))) (reeIntermediateCurve_factor n))⟩

theorem reeFullGeometricInertia_order_one_iff_off_branch (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (reeGeometricStabilizer n p) = 1 ↔
      reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ∉ reeIntermediateDifferentialBranchLocus n := by
  refine ⟨fun hcard hbranch => ?_, reeFullGeometricInertia_order_one_off_branch n p hb hx⟩
  by_cases hn : n = 0
  · subst n
    exact hx (reeIntermediate_zero_no_offMarked_differential_branch _ hbranch)
  · have hi := (reeFullGeometricInertia_offMarked_branch_order n p hbranch hx).symm.trans hcard
    have he := e_add n
    have hlt := three_h_lt_q (show 1 ≤ n by omega)
    omega

theorem reeFullGeometricInertia_zero_offMarked_order_one {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme 0)
    (hb : reeQuotientCurve 0 (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme 0))
    (hx : reeQuotientCurve 0 (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve 0 (markedPoint 0)) :
    Nat.card (reeGeometricStabilizer 0 p) = 1 := by
  apply reeFullGeometricInertia_order_one_off_branch 0 p hb hx
  exact fun hbranch => hx (reeIntermediate_zero_no_offMarked_differential_branch _ hbranch)

theorem reeFullGeometricInertia_zero_offMarked_eq_bot {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme 0)
    (hb : reeQuotientCurve 0 (p (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme 0))
    (hx : reeQuotientCurve 0 (p (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve 0 (markedPoint 0)) :
    reeGeometricStabilizer 0 p = ⊥ := by
  exact Subgroup.card_eq_one.mp (reeFullGeometricInertia_zero_offMarked_order_one p hb hx)

theorem reeFullGeometricInertia_positive_actual_profile {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : gluedBaseScheme n, b ≠ reeQuotientCurve n (markedPoint n) ∧
      reeIntermediateDifferentIdealBranchLocus n = {reeQuotientCurve n (markedPoint n), b} ∧
      ∀ (K : Type) [Field K] (p : Spec (.of K) ⟶ gluedScheme n),
        reeQuotientCurve n (p (IsLocalRing.closedPoint K)) = b →
        IsCyclic (reeGeometricStabilizer n p) ∧
          Nat.card (reeGeometricStabilizer n p) = e n ∧
          (Nat.card (reeGeometricStabilizer n p)).Coprime 3 := by
  obtain ⟨b, hbm, hbranch⟩ := reeIntermediate_positive_differential_branch_locus hn
  refine ⟨b, hbm, (reeIntermediateDifferentIdealBranchLocus_eq n).trans hbranch, ?_⟩
  intro K _ p hp
  have hx := hp.trans_ne hbm
  have hb : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ∈ reeIntermediateDifferentialBranchLocus n := by
    rw [hp, hbranch]
    simp
  exact ⟨reeGeometricStabilizer_isCyclic n p hx,
    reeFullGeometricInertia_offMarked_branch_order n p hb hx,
    reeGeometricStabilizer_coprime_three n p hx⟩

end Ree.RationalEquationField
