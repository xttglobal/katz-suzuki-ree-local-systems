/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossClosureKernel
import SuzukiGrossMonodromyRigidityApplication

/-! Identify the original Suzuki Airy sheaf on a fixed geometric stalk.
The Gross scalar and all local chart choices occur inside the proof. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Module
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation "kbar" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : kbar)] [Fintype (SuzukiField n)ˣ]

abbrev originalAffinePoint := closureWildPoint n C ≫ affineInclusion kbar
abbrev originalAffineModule := (pointSections (fourthCoefficientField ℓ) (originalAffinePoint n C)).obj
  (CoverInclusion.V (actualAiryFamilyPhase (K := kbar) n) ℓ)
abbrev originalAffineAction := suzukiFamilyStalkAction ℓ (closureWildPoint n C) (originalAffinePoint n C)
  rfl (actualAiryFamilyPhase (K := kbar) n)

variable (A : originalAffineAction n C ℓ) [FiniteDimensional (fourthCoefficientField ℓ) (originalAffineModule n C ℓ)]
  (rankA : finrank (fourthCoefficientField ℓ) (originalAffineModule n C ℓ) = D n)
  (P : PublishedSuzukiCover n C.value) (K : ClosureKummerMark n C)
  (inputs : FourierComparisonInputs ℓ)

variable (desc : ∀ κ, closedDescendedAction n C κ ℓ)
  [fd : ∀ κ, FiniteDimensional (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ)]
  (rankD : ∀ κ, finrank (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ) = D n)

abbrev closureExtendedAction (κ : kbarˣ) :=
  suzukiScalarExtension n (closedNormalizedAction n C κ ℓ (desc κ)).action (rankD κ)

/-- The only project-specific intermediate supplied here is physical
rigidity on the normalized Kummer cover. The original-phase change of
variables gives it by `suzukiAiryPhysicalRigidity`. -/
theorem katzOriginalSuzuki_of_kummerRigidity (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (std : CompleteValuationTheory)
    (orbits : CompleteFibreInertiaOrbits (k := kbar) inverseGrossParameter C.value)
    (ramification : LaurentKummerRamification) (invariance : FrobeniusFactorEtaleInvariance)
    (table : BorelDegreeBound n (AlgebraicClosure (fourthCoefficientField ℓ)))
    (exceptional : ExceptionalCharacters n (AlgebraicClosure (fourthCoefficientField ℓ)))
    (localIrred : ∀ κ, (closureStalkRepresentation n C κ ℓ inputs.transport).IsIrreducible)
    (absIrred : ∀ κ, Representation.IsIrreducible
      ((closureExtendedAction n C ℓ desc rankD κ).comp (closureInertiaMap n C)))
    (groups : ∀ κ, aknotDescentComparison n κ ℓ (closureWildPoint n C) (originalAffinePoint n C)
      (closureFourierPoint n C κ) rfl (closurePoint_over n C κ) A (desc κ) rankA (rankD κ))
    (rigidity : ∀ κ, AiryPhysicalRigidity (n := n) (closureTameInertia n C K) (closureInertiaMap n C)
      (closureKummerDeck n C K) (closureExtendedAction n C ℓ desc rankD κ) (closureGrossQuotient n C P)) :
    let H := (suzukiScalarExtension n A.action rankA).toHomUnits.range
    geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) := by
  obtain ⟨κ, compare⟩ := closureNormalizedImage n C P K ℓ hn std orbits ramification table exceptional
  letI := localIrred κ
  have result := compare (desc κ) (rankD κ) (absIrred κ)
    (closureKatzChartKernel n C κ ℓ std hn hℓ inputs (desc κ) (rankD κ)) (rigidity κ)
  exact originalAiryGeometricImage n κ ℓ (closureWildPoint n C) (originalAffinePoint n C)
    (closureFourierPoint n C κ) rfl (closurePoint_over n C κ) A (desc κ) rankA (rankD κ) invariance (groups κ) result

end Suzuki.GrossMonodromy
