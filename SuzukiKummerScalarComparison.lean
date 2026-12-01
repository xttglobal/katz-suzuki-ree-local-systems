/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKatzOriginalAffineEndpoint
import PointedScalarExtension

/-! Scalar extension of the two Suzuki actions on the Kummer source. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Katz Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 3500
local notation "kbar" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (K : ClosureKummerMark n C) (ℓ : ℕ) [Fact ℓ.Prime]
  (desc : ∀ κ, closedDescendedAction n C κ ℓ)
  [fd : ∀ κ, FiniteDimensional (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ)]
  (rankD : ∀ κ, finrank (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ) = D n)
  (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
  (original : closureOriginalAffineStalks n C K ℓ)
local notation "y" => closureKummerAffinePoint n C K
local notation "diagram" => closureKummerRigidityDiagram n C K subgroup
local notation "T" => fourthCoefficientField ℓ

theorem closureStalkFunctoriality_of_native (κ : kbarˣ)
    (native : ∀ γ, NormalizedKummerFourierIsoAt kbar n ℓ κ γ →
      Nonempty (Representation.Equiv
        (((closedNormalizedAction n C κ ℓ (desc κ)).action).comp (diagram).cover)
        (((original.atPoint γ).action.comp (closureAffinePowerEquiv n C K invariance γ).toMonoidHom).comp (diagram).fill))) :
    closureOriginalStalkFunctoriality n C K ℓ desc rankD subgroup invariance original κ := by
  intro γ iso
  obtain ⟨e⟩ := native γ iso
  let rankA := original.rankAt γ
  have pos : 0 < finrank T (OriginalAffineAiryStalk n ℓ (y ≫ affineKummerOriginalMap kbar n γ)) := by
    rw [rankA,D]
    exact Nat.mul_pos (h_pos n) (Nat.sub_pos_of_lt (q_gt_one n))
  letI := Module.finite_of_finrank_pos pos
  exact ⟨Katz.scalarChangeRestricted (AlgebraicClosure T)
    (closedNormalizedAction n C κ ℓ (desc κ)).action (original.atPoint γ).action
    (diagram).cover (diagram).fill (closureAffinePowerEquiv n C K invariance γ).toMonoidHom
    (Module.finBasisOfFinrankEq T (descendedChartModule n C ℓ κ) (rankD κ))
    (Module.finBasisOfFinrankEq T (OriginalAffineAiryStalk n ℓ (y ≫ affineKummerOriginalMap kbar n γ)) rankA) e⟩

end Suzuki.GrossMonodromy
