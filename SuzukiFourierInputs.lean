/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossClosurePoint

/-! Cohomological inputs used on the descended Suzuki stalk and its
inertia representation in the chosen common valued closure. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Ladic Suzuki.FiniteCoverStalk
set_option autoImplicit false

structure FourierComparisonInputs (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  transport : InertiaPoint.GeometricPointTransport
  automorphisms : ChartInertia.IsometricAutomorphismExtension
  compactification : NagataCompactificationOverField
  baseChange : FiniteCoverBaseChange ℓ
  wittRank : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ)
  localization : OnePunctureLocalization ℓ (fourthCoefficientField ℓ)
  curveBetti : ArtinSchreierBetti ℓ (fourthCoefficientField ℓ)
  identity : CompactIdentity (fourthCoefficientField ℓ)
  nearby : Katz.GaussChartSpecialization.SmoothNearbyCyclesComparison

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (κ : GeometricConstantsˣ) (ℓ : ℕ) [Fact ℓ.Prime]

abbrev closureStalkRepresentation (transport : InertiaPoint.GeometricPointTransport) :=
  @OuterFourier.stalkRepresentation n GeometricConstants C.Ω _ _ _ _
    (constantsInMarkedBase n) (constantsInChartField n) (constantsInChartField_scalarTower n)
    (scaledChartBaseAlgebra n κ C.Ω) (closureChartAlgebra n C κ) (closureChartTower n C κ)
    C.value ℓ _ transport

end Suzuki.GrossMonodromy
