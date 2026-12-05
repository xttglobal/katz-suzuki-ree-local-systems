/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiFullInertiaRigiditySource
import SuzukiFiniteRigiditySource
import SuzukiWittPhysicalRigiditySource
import SuzukiOriginalRigiditySource
import Full.SuzukiIntegration.FullInertia

/-! Physical rigidity of the original affine Suzuki Fourier system,
applied on the inverse Kummer affine charts. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.WittAiry Polynomial Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
local notation "k" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
    (P : PublishedSuzukiCover n C.value) (subgroup : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance)
    (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
    (lisse : IsLisseOfRank (katzOriginalAirySheaf («k» := GeometricConstants) n ℓ) (D n))
local notation "T" => fourthCoefficientField ℓ
local notation "E" => AlgebraicClosure (fourthCoefficientField ℓ)
local notation "y" => closureKummerAffinePoint n C K
local notation "orig" => katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
local instance freeOriginalRigidityInst0 : Algebra k (closureAlgebraicCore n C) := closureCoreConstants n C
local instance freeOriginalRigidityInst1 : TopologicalSpace (G n) := ⊥
local instance freeOriginalRigidityInst2 : DiscreteTopology (G n) := ⟨rfl⟩

theorem closureOriginalOnePunctureRigidity_of_source_free (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (normal : NormalOpenFundamentalSurjectivity) (physical : WittAiryPhysicalRigidity) :
    closureOriginalOnePunctureRigidity n C K ℓ P subgroup invariance orig := by
  intro γ gA hg ρ sA hLocal
  let x := y ≫ affineKummerOriginalMap k n γ
  let S := katzOriginalAirySheaf («k» := k) n ℓ
  let rankA := (orig).rankAt γ
  have hd : 2 ≤ D n := by
    change 2 ≤ h n * (q n-1)
    have h₁ := h_ge_two (n := n) hn
    have h₂ := q_gt_one n
    exact h₁.trans (Nat.le_mul_of_pos_right _ (by omega))
  have pos : 0 < finrank T (OriginalAffineAiryStalk n ℓ x) := by
    change 0 < finrank T (OriginalAffineAiryStalk n ℓ (y ≫ affineKummerOriginalMap k n γ))
    rw [rankA]
    omega
  letI := Module.finite_of_finrank_pos pos
  let basis := Module.finBasisOfFinrankEq T (OriginalAffineAiryStalk n ℓ x) rankA
  have unit : IsUnit (ℓ : k[X]) := by
    rw [← map_natCast (Polynomial.C : k →+* k[X])]
    exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : k))).map Polynomial.C
  let r := std.realization x S (D n) unit lisse
  let R := scalarExtension E basis r.action
  let g := gA.comp (closureAffinePowerEquiv n C K invariance γ).symm.toMonoidHom
  change Nonempty (Representation.Equiv R (ρ.comp g))
  obtain ⟨D₀,range⟩ := closureOriginalFullInertiaRange_free n C K subgroup invariance γ
  have cont := closureOriginalCompetitor_continuous n C K P subgroup invariance normal γ gA hg
  apply physical ℓ hℓ (wittFirst k n) (wittSecond k n) (D n) hd
    (suzukiWittAiry_degree («k» := k) n hn) x _ D₀ std S
    (suzukiWittAiry_identification («k» := k) n ℓ) unit lisse basis g cont ρ
  obtain ⟨e⟩ := hLocal
  refine ⟨e.toLinearEquiv,?_⟩
  intro s v
  have h := Set.mem_range_self (f := D₀.loop) s
  rw [range] at h
  obtain ⟨u,hu⟩ := h
  rw [←hu]
  exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' u) v

end Suzuki.GrossMonodromy

/-! Generated copy for `Full/SuzukiIntegration`: the declarations above are those of `SuzukiOriginalRigiditySource.lean` with `CompleteValuationTheory` / `IsometricAutomorphismExtension` removed and the `_free` replacements threaded through (suffix `_free`). -/
