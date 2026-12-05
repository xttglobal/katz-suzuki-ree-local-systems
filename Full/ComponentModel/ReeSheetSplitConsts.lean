/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeCuspPiecesSheet
import Full.ComponentModel.ReeBridgeTargets

/-! # The residue constants of the split chart, read on either factor

`reeSplit_factor_constants hn std p β : factorProj n β p ∘ reeResidueConstants (some p) =
algebraMap k₀ Bk ∘ eC`, the `hκ` of `splitOtherTarget_bridge` (for `β` and for `!β`).
-/
noncomputable section
namespace Ree.RationalEquationField
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz
  Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower Ree.ChartImage
  Katz.ComponentModel Ree.ComponentModel Ree.ComponentModel.Assembly Ree.InfinityChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} (hn : 1 ≤ n) (std : Katz.LaurentCompletionTheory)

theorem reeSplit_factor_constants (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool) :
    (factorProj n β p).comp (reeResidueConstants hn std (some p)) =
      (algebraMap (Ree.LaurentTower.Constants n)
        (QuadraticASCurveAlgebra (Ree.LaurentTower.Constants n))).comp
        (eC (reeSignedCompletion hn std)) := by
  cases β <;> (apply RingHom.ext; intro x; rfl)

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeSplit_factor_constants
