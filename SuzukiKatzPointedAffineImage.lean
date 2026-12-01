/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiPointedKummerScalar
import SuzukiDescendedLisse
import SuzukiInverseKummerOpen

/-! The image on the original Suzuki affine sheaf using a single pointed
lisse realization. Its rank, the descended actions and the comparison
intertwiners on the Kummer cover are constructed here. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Katz Module
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 3500
local notation "K₀" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] [Fintype (SuzukiField n)ˣ]
    (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
    (reflects : FrobeniusReflectsLisse (fourthCoefficientField ℓ))
    (coherence : PointSectionPullbackCoherence (fourthCoefficientField ℓ))
    (lisseA : IsLisseOfRank (katzOriginalAirySheaf (k := GeometricConstants) n ℓ) (D n))
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ)
local notation "T" => fourthCoefficientField ℓ
local notation "Ebar" => AlgebraicClosure T
local notation "lisseD" => katzDescendedOpen_lisse n ℓ std reflects lisseA changeBase scale
local notation "desc" => realizedDescendedAction n C ℓ std lisseD coherence
local notation "rankD" => descendedAmbientRank n C ℓ std lisseD
local notation "orig" => katzOriginalAffinePowerStalks n ℓ std lisseA (closureKummerAffinePoint n C K)

private noncomputable def pointedFinite (κ : K₀ˣ) :
    FiniteDimensional T (descendedChartModule n C ℓ κ) :=
  Module.Finite.of_basis (descendedAmbientBasis n C ℓ std lisseD κ)

def pointedExtendedAction (κ : K₀ˣ) :=
  letI : ∀ u, FiniteDimensional T (descendedChartModule n C ℓ u) :=
    pointedFinite n C ℓ std reflects lisseA changeBase scale
  closureExtendedAction n C ℓ desc rankD κ

theorem katzSuzukiPointedAffineImage (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (P : PublishedSuzukiCover n C.value) (inputs : FourierComparisonInputs ℓ)
    (valued : CompleteValuationTheory)
    (orbits : CompleteFibreInertiaOrbits (k := GeometricConstants) inverseGrossParameter C.value)
    (ramification : LaurentKummerRamification) (table : BorelDegreeBound n Ebar)
    (exceptional : ExceptionalCharacters n Ebar)
    (localIrred : ∀ κ, (closureStalkRepresentation n C κ ℓ inputs.transport).IsIrreducible)
    (absIrred : ∀ κ, Representation.IsIrreducible
      ((pointedExtendedAction n C ℓ std reflects coherence lisseA changeBase scale κ).comp (closureInertiaMap n C)))
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (fills : closureGrossFilling n C K P subgroup)
    (rigid : closureOriginalOnePunctureRigidity n C K ℓ P subgroup invariance orig)
    (normal : NormalOpenFundamentalSurjectivity) :
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ orig γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) := by
  letI : ∀ u, FiniteDimensional T (descendedChartModule n C ℓ u) :=
    pointedFinite n C ℓ std reflects lisseA changeBase scale
  exact katzSuzukiAffineImage_viaKummer n C K ℓ P inputs desc rankD subgroup invariance orig hn hℓ
    valued orbits ramification table exceptional localIrred absIrred
    (realizedKummerStalkFunctoriality n C ℓ std lisseD coherence K lisseA subgroup invariance)
    fills rigid (inverseKummerFundamental_onto GeometricConstants normal K.point.val) changeBase scale

end Suzuki.GrossMonodromy
