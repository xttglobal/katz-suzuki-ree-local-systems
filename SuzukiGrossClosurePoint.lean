/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossValuedClosure
import SuzukiGrossChartConstants
import SuzukiOriginalGeometricMonodromy
import SuzukiActualLocalBorel
import SuzukiGrossMonodromyLissePullback

/-! The chosen chart embedding over the single normalized Gross closure.
All stalks in the final comparison use the geometric point below. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic
set_option autoImplicit false
local notation "kbar" => GeometricConstants
local notation "B" => InertiaPoint.Base
local notation "M" => OuterChartField

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (κ : kbarˣ)

abbrev closureChartAlgebra : Algebra (M n) C.Ω := by
  letI := scaledChartBaseAlgebra n κ C.Ω
  exact (closure_chart_embedding n C κ).toRingHom.toAlgebra

theorem closureChartTower :
    @IsScalarTower (B n) (M n) C.Ω (inferInstance : SMul (B n) (M n))
      (closureChartAlgebra n C κ).toSMul (scaledChartBaseAlgebra n κ C.Ω).toSMul :=
  chartScalarTower n C κ _

abbrev closureFourierPoint :=
  @OuterFourier.b n C.Ω _ (closureChartAlgebra n C κ) kbar _ (constantsInChartField n)

theorem closurePoint_over :
    scaledTorusPoint (Ω := C.Ω) n κ ≫ affineInclusion kbar = closureFourierPoint n C κ := by
  exact (grossPoint_scaledToKatz (Ω := C.Ω) n κ).trans
    (@InertiaPoint.parameter_factors n kbar C.Ω _ _ (constantsInMarkedBase n) (constantsInChartField n)
      (constantsInChartField_scalarTower n) (scaledChartBaseAlgebra n κ C.Ω)
      (closureChartAlgebra n C κ) (closureChartTower n C κ)).symm

abbrev closedDescendedAction (ℓ : ℕ) [Fact ℓ.Prime] :=
  suzukiFamilyStalkAction ℓ (scaledTorusPoint (Ω := C.Ω) n κ) (closureFourierPoint n C κ)
    (closurePoint_over n C κ) (DescendedFibre.family (k := kbar) n)

/-- Functoriality of the lisse action at the normalized point, applied
to the sheaf of the descended Witt phase. -/
def closedNormalizedAction (ℓ : ℕ) [Fact ℓ.Prime] (desc : closedDescendedAction n C κ ℓ) :=
  desc.pullback (grossToDescendedSchemeMap n κ)
    (descendedPoint (k := kbar) (Ω := C.Ω) grossInverseUnit)
    ((Category.assoc _ _ _).symm.trans (closurePoint_over n C κ))

theorem closedNormalizedAction_eq (ℓ : ℕ) [Fact ℓ.Prime] (desc : closedDescendedAction n C κ ℓ) :
    (closedNormalizedAction n C κ ℓ desc).action =
      desc.action.comp (grossToDescendedFundamentalGroup (Ω := C.Ω) n κ) := rfl

end Suzuki.GrossMonodromy
