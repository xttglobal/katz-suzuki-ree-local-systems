/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKatzMonodromy
import SuzukiGrossMonodromyRigidNative
import SuzukiGrossMonodromyOriginalAffineStalk

/-! Physical rigidity for the marked closure, with the original affine
Fourier sheaf selected before making the comparison. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Module
set_option autoImplicit false

local notation "kbar" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (K : ClosureKummerMark n C) (ℓ : ℕ) [Fact ℓ.Prime]

abbrev closureKummerAffinePoint :=
  filledKummerPoint n (closureWildPoint n C) K.point

abbrev closureKummerRigidityDiagram (subgroup : ConnectedRegularCoverSubgroup) :=
  nativeKummerAffineDiagram n (closureWildPoint n C) K.action K.point K.regular subgroup

variable (P : PublishedSuzukiCover n C.value)
  (desc : ∀ κ, closedDescendedAction n C κ ℓ)
  [fd : ∀ κ, FiniteDimensional (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ)]
  (rankD : ∀ κ, finrank (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ) = D n)
  (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)

local notation "Ebar" => AlgebraicClosure (fourthCoefficientField ℓ)
local notation "Dgm" => closureKummerRigidityDiagram n C K subgroup
local notation "deck" => closureKummerDeck n C K
local notation "gross" => closureGrossQuotient n C P
local notation "iZero" => closureTameInertia n C K
local notation "iInf" => closureInertiaMap n C
local notation "extended" => closureExtendedAction n C ℓ desc rankD

abbrev closureKummerRigidityInput (κ : kbarˣ) : Type _ :=
  @KummerRigidityInputs
    (FiniteEtaleFundamentalGroup (closureWildPoint n C))
    (FiniteEtaleFundamentalGroup K.point.val)
    (FiniteEtaleFundamentalGroup (closureKummerAffinePoint n C K))
    (Multiplicative (ZMod (e n))) _ _ _ _ kbar _ _ Ebar _
    (W n Ebar) (W n Ebar) _ _ _ _
    (ChartInertia.preserving (B := LaurentSeries kbar) C.value)
    (ChartInertia.preserving (B := LaurentSeries kbar) C.value) _ _
    (deck) (Dgm) n ℓ _ κ iZero iInf (extended κ) (gross)

variable (rigidInput : ∀ κ : kbarˣ, closureKummerRigidityInput n C K ℓ P desc rankD subgroup κ)

include subgroup rigidInput in
/-- The marked original and descended systems meet the normalized Kummer
rigidity criterion on the common valued closure. -/
theorem closureAiryPhysicalRigidity (κ : kbarˣ) (ramification : LaurentKummerRamification)
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ) :
    AiryPhysicalRigidity (n := n) iZero iInf (deck) (extended κ) (gross) := by
  letI := closure_extends_laurent n C
  have tame := suzukiKummerBranchInputs (k := kbar) C.value C.dense n K.path K.action K.point
    K.regular ramification P.Y P.action P.p P.regular (P.tame K.path)
  exact nativeSuzukiAiryPhysicalRigidity (E := Ebar) (V := W n Ebar) (VA := W n Ebar) n (closureWildPoint n C) K.action K.point K.regular subgroup
    ℓ κ iZero iInf (extended κ) (gross)
    (rigidInput κ)
    changeBase scale tame.1

section OriginalImage
variable [NeZero (ℓ : kbar)] [Fintype (SuzukiField n)ˣ]
  (A : originalAffineAction n C ℓ)
  [FiniteDimensional (fourthCoefficientField ℓ) (originalAffineModule n C ℓ)]
  (rankA : finrank (fourthCoefficientField ℓ) (originalAffineModule n C ℓ) = D n)
  (inputs : FourierComparisonInputs ℓ)

include K P subgroup invariance rigidInput in
/-- Katz's original Suzuki Airy system has Suzuki geometric image. The
Kummer rigidity is proved from the Fourier sheaf isomorphism and
physical rigidity on the original affine line. -/
theorem katzOriginalSuzuki (hn : 1 ≤ n) (hℓ : ℓ ≠ 2) (std : CompleteValuationTheory)
    (orbits : CompleteFibreInertiaOrbits (k := kbar) inverseGrossParameter C.value)
    (ramification : LaurentKummerRamification)
    (table : BorelDegreeBound n Ebar) (exceptional : ExceptionalCharacters n Ebar)
    (localIrred : ∀ κ, (closureStalkRepresentation n C κ ℓ inputs.transport).IsIrreducible)
    (absIrred : ∀ κ, Representation.IsIrreducible ((extended κ).comp iInf))
    (groups : ∀ κ, aknotDescentComparison n κ ℓ (closureWildPoint n C) (originalAffinePoint n C)
      (closureFourierPoint n C κ) rfl (closurePoint_over n C κ) A (desc κ) rankA (rankD κ))
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ) :
    let H := (suzukiScalarExtension n A.action rankA).toHomUnits.range
    geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) :=
  katzOriginalSuzuki_of_kummerRigidity n C ℓ A rankA P K inputs desc rankD hn hℓ std orbits
    ramification invariance table exceptional localIrred absIrred groups
    (fun κ => closureAiryPhysicalRigidity n C K ℓ P desc rankD subgroup rigidInput κ
      ramification changeBase scale)

end OriginalImage

end Suzuki.GrossMonodromy
