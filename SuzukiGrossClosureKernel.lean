/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyLocalApplication
import SuzukiGrossClosureComparison
import SuzukiFourierInputs

/-! Apply the Fourier-stalk factorization with the chart embedding and
valued field already chosen. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (κ : GeometricConstantsˣ) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
  [Fintype (SuzukiField n)ˣ]

theorem closureKatzChartKernel (std : CompleteValuationTheory) (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (inputs : FourierComparisonInputs ℓ) (desc : closedDescendedAction n C κ ℓ)
    (rank : Module.finrank (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ) = D n)
    [irred : (closureStalkRepresentation n C κ ℓ inputs.transport).IsIrreducible] :
    (chartBorelOverGross n κ C.Ω C.value (closure_chart_embedding n C κ)).ker ≤
      ((closedNormalizedAction n C κ ℓ desc).action.comp (closureInertiaMap n C)).ker := by
  letI := scaledChartBaseAlgebra n κ C.Ω
  let a : OuterChartField n →ₐ[InertiaPoint.Base n] C.Ω := closure_chart_embedding n C κ
  have chosen :
      @presentedChartEmbedding n C.Ω _ _ κ (scaledChartBaseAlgebra n κ C.Ω)
        (closureChartAlgebra n C κ) (closureChartTower n C κ) rfl = a := by
    exact AlgHom.ext (fun _ => rfl)
  change (chartBorelOverGross n κ C.Ω C.value a).ker ≤ _
  rw [← chosen]
  exact @descendedGrossMonodromy_chartKernel n C.Ω _ _ _ _ κ C.value _ _ ℓ _ _ _
    (scaledChartBaseAlgebra n κ C.Ω) (closureChartAlgebra n C κ) (constantsInChartField n)
    (constantsInChartField_scalarTower n) (closureChartTower n C κ) rfl
    (closedNormalizedAction n C κ ℓ desc) hn hℓ (closure_extends_chart n C κ std a)
    (closure_dense_chart n C κ a) inputs.transport rank irred inputs.automorphisms
    inputs.compactification inputs.baseChange inputs.wittRank inputs.localization inputs.curveBetti
    inputs.identity inputs.nearby

end Suzuki.GrossMonodromy
