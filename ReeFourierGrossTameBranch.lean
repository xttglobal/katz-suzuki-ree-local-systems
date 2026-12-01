/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossKummer
import Ree.FullActualGeometricInertiaOrder
import Ree.FullActualDifferentialBranch

/-! The tame branch in the same orbit-normalized coordinate that was
used for the signed Laurent point. All stabilizer information refers
to the original proper equation curve. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

theorem reeOrbitNormalized_tameStabilizer {n : ℕ} (hn : 1 ≤ n)
    {K : Type} [Field K] (p : Spec (.of K) ⟶ gluedScheme n)
    (h : (originalOrbitBranchNormalizedCurve hn).hom
      (reeQuotientCurve n (p (IsLocalRing.closedPoint K))) = baseFinitePoint n 0) :
    IsCyclic (reeGeometricStabilizer n p) ∧
    Nat.card (reeGeometricStabilizer n p) = e n ∧ (e n).Coprime 3 := by
  have hp : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) = originalOrbitTameBranch hn :=
    (originalOrbitBranchNormalizedCurve hn).hom.isOpenEmbedding.injective
      (h.trans (originalOrbitBranchNormalizedCurve_tame hn).symm)
  have hnz := hp.trans_ne (originalOrbitTameBranch_profile hn).1
  have hBranch : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ∈
      reeIntermediateDifferentialBranchLocus n := by
    rw [← reeFullDifferentialBranchLocus_eq_intermediate, hp,
      (originalOrbitTameBranch_profile hn).2]
    simp
  have horder := reeFullGeometricInertia_offMarked_branch_order n p hBranch hnz
  refine ⟨reeGeometricStabilizer_isCyclic n p hnz, horder, ?_⟩
  rw [← horder]
  exact reeGeometricStabilizer_coprime_three n p hnz

/-- Every element of the tame stabilizer is killed by taking the
degree-e power. Abhyankar's lemma uses this exact ramification order. -/
theorem reeOrbitNormalized_tamePower {n : ℕ} (hn : 1 ≤ n)
    {K : Type} [Field K] (p : Spec (.of K) ⟶ gluedScheme n)
    (h : (originalOrbitBranchNormalizedCurve hn).hom
      (reeQuotientCurve n (p (IsLocalRing.closedPoint K))) = baseFinitePoint n 0)
    (t : reeGeometricStabilizer n p) :
    (t : ReeMatrixGroup n) ^ e n = 1 := by
  have hc := (reeOrbitNormalized_tameStabilizer hn p h).2.1
  rw [← hc]
  exact congrArg Subtype.val (pow_card_eq_one' (x := t))

end Ree.RationalEquationField
