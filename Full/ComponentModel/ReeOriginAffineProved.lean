/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeOriginAffinePiece
import Full.ComponentModel.ReeOriginConstValues

/-! # The origin affine chart piece, proved

`reeOriginAffineInput_proved : ReeOriginAffineInput hn std`. This discharges the former in-progress
input R2″. It is `reeOriginAffineInput_of_values` (`ReeOriginAffinePiece.lean`) with the two
origin constant-model values `originConstZ`, `originConstW` (`ReeOriginConstValues.lean`) at the
signed completion. -/

noncomputable section
namespace Ree.RationalEquationField
open Polynomial CategoryTheory AlgebraicGeometry Ladic Katz Katz.GaussChartSpecialization
  Ree.LaurentTower Katz.ComponentModel Ree.ComponentModel Katz.ComponentModel.OriginAffine
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 6500
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)

/-- **The origin affine chart piece** (formerly the in-progress input R2″). -/
theorem reeOriginAffineInput_proved : ReeOriginAffineInput hn std :=
  reeOriginAffineInput_of_values hn std
    (Ree.ComponentModel.OriginChart.originConstZ _ _)
    (Ree.ComponentModel.OriginChart.originConstW _ _)

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeOriginAffineInput_proved
