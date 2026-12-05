/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiWittAiryInertia
import SuzukiFullInertiaRigiditySource
import SuzukiPointedAffineStalks
import SuzukiOriginalInertiaIrreducible
import Full.SuzukiIntegration.FullInertia

/-! Full inertia on the original affine Suzuki Airy sheaf, in the same
coordinates and on the same geometric stalk used by Kummer comparison. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.WittAiry Polynomial Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 5000
local notation "K₀" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
    (lisse : IsLisseOfRank (katzOriginalAirySheaf (k := GeometricConstants) n ℓ) (D n))
local notation "T" => fourthCoefficientField ℓ
local notation "Ebar" => AlgebraicClosure (fourthCoefficientField ℓ)
local notation "y" => closureKummerAffinePoint n C K
local notation "orig" => katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
local instance freeInertiaIrreducibleInst0 : Algebra K₀ (closureAlgebraicCore n C) := closureCoreConstants n C

theorem closureOriginalInertiaIrreducible_free (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (swan : WittAirySwan) (γ : K₀ˣ) : Representation.IsIrreducible
      ((closureOriginalAffineRepresentation n C K ℓ orig γ).comp (closureOriginalInertiaMap n C K subgroup invariance γ)) := by
  let x := y ≫ affineKummerOriginalMap K₀ n γ
  let S := katzOriginalAirySheaf (k := K₀) n ℓ
  let rankA := (orig).rankAt γ
  have hd : 0 < D n := Nat.mul_pos (h_pos n) (Nat.sub_pos_of_lt (q_gt_one n))
  have pos : 0 < finrank T (OriginalAffineAiryStalk n ℓ x) := by
    change 0 < finrank T (OriginalAffineAiryStalk n ℓ (y ≫ affineKummerOriginalMap K₀ n γ))
    rw [rankA]; exact hd
  letI := Module.finite_of_finrank_pos pos
  let basis := Module.finBasisOfFinrankEq T (OriginalAffineAiryStalk n ℓ x) rankA
  have unit : IsUnit (ℓ : K₀[X]) := by
    rw [← map_natCast (Polynomial.C : K₀ →+* K₀[X])]
    exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : K₀))).map Polynomial.C
  let r := scalarExtension Ebar basis (std.realization x S (D n) unit lisse).action
  obtain ⟨chart,range⟩ := closureOriginalFullInertiaRange_free n C K subgroup invariance γ
  apply irreducible_of_fullInertia hd r _ chart.loop range
  exact swan ℓ hℓ (wittFirst K₀ n) (wittSecond K₀ n) (D n) hd
    (suzukiWittAiry_degree (k := K₀) n hn) x _ chart std S (suzukiWittAiry_identification (k := K₀) n ℓ)
    unit lisse basis

end Suzuki.GrossMonodromy

/-! Generated copy for `Full/SuzukiIntegration`: the declarations above are those of `SuzukiOriginalInertiaIrreducible.lean` with `CompleteValuationTheory` / `IsometricAutomorphismExtension` removed and the `_free` replacements threaded through (suffix `_free`). -/
