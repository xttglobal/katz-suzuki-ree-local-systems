/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeCuspPiecesHyps
import Full.ComponentModel.ReeCriticalGeneric
import ReeExactCriticalGauge
import Full.ReeChartImageModel.SignedBase

/-! # The chosen sheet data of the critical components

For a critical label `p` and a sheet `β` (`false`: `z = z₀`, `true`: `z = −z₀`):

* `reeSheetDataOf hn v constants tower ht p β : SheetData v n s` in the setting of
  `ReeChosenChartModels`: `criticalSheetData hn c_p b_p z y …` with `c_p = embeddedCriticalCentre`,
  `b_p = geometryCriticalScales`, `z₀ = originalEmbeddedCriticalKummer` (`z₀² = s c_p`),
  `y = θ = tower (originalEmbeddedCriticalOrdinate)` (`θ³ − θ = Φ(c_p)`);
* `reeSheetData hn std p β : SheetData v₁ n sv`, its instance over the signed completion.

The hypotheses: `hs = geometryChart_pole_value`, `hc = reeGeometry_centre_value`,
`hb = reeGeometry_scale_sq`, `hcrit = reeCriticalCentre_crit`,
`hquad = geometryCriticalScale_normalized`, `hε = reeGeometry_scale_div_centre_le_one`
(strict form `reeGeometry_scale_div_centre_lt_one`).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Ree Ree.LaurentTower Ree.ComponentModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

section General
variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
  [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)

/-- The critical centre is a critical point of the descended phase. -/
theorem reeCriticalCentre_crit (p : (FiniteConstants n)ˣ × FiniteConstants n) :
    (descentPhase n (tower (originalClusterS n))).derivative.eval (embeddedCriticalCentre hn tower p) = 0 := by
  rw [← descentPhase_map tower n (originalClusterS n), derivative_map]
  change ((descentPhase n (originalClusterS n)).derivative.map tower).eval
    (tower ((originalExactCriticalCenter hn p.1 p.2 : firstField n) : Extension n)) = 0
  rw [eval_map_apply, originalExactCriticalCenter_original_isRoot, map_zero]

/-- The Kummer root of sheet `β`: `z₀` (`β = false`) or `−z₀` (`β = true`). -/
def reeSheetKummer (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool) : L :=
  if β then -originalEmbeddedCriticalKummer hn v constants tower ht p
  else originalEmbeddedCriticalKummer hn v constants tower ht p

theorem reeSheetKummer_sq (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool) :
    reeSheetKummer hn v constants tower ht p β ^ 2 =
      tower (originalClusterS n) * embeddedCriticalCentre hn tower p := by
  unfold reeSheetKummer
  split
  · rw [neg_sq]; exact originalEmbeddedCriticalKummer_square hn v constants tower ht p
  · exact originalEmbeddedCriticalKummer_square hn v constants tower ht p

/-- **The chosen sheet data** of the critical component `(p, β)`. -/
def reeSheetDataOf [Infinite L] (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool) :
    SheetData v n (tower (originalClusterS n)) :=
  criticalSheetData hn (embeddedCriticalCentre hn tower p)
    (geometryCriticalScales hn v constants tower ht p : L) (reeSheetKummer hn v constants tower ht p β)
    (tower (originalEmbeddedCriticalOrdinate hn tower p))
    (geometryChart_pole_value v tower ht) (reeGeometry_centre_value hn v tower ht p)
    (reeGeometry_scale_sq hn v constants tower ht p) (reeCriticalCentre_crit hn tower p)
    (geometryCriticalScale_normalized hn v constants tower ht p)
    (reeGeometry_scale_div_centre_le_one hn v constants tower ht p)
    (reeSheetKummer_sq hn v constants tower ht p β)
    (originalEmbeddedCriticalOrdinate_equation hn tower p)

end General

end Katz.ComponentModel

namespace Ree.RationalEquationField
open Katz.ComponentModel Ree.LaurentTower Ree.ComponentModel

variable {n : ℕ} (hn : 1 ≤ n) (std : Katz.LaurentCompletionTheory)

/-- **The chosen sheet data over the signed completion** (shared by the cusp pieces and the
split piece of `ReeSheetCharts hn std p β`). -/
def reeSheetData (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool) :
    SheetData (reeSignedCompletion hn std).v n
      (signedChartCompleteUnit hn (reeSignedCompletion hn std).embed : (reeSignedCompletion hn std).L) :=
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  reeSheetDataOf hn (reeSignedCompletion hn std).v (signedCompletedConstants hn std)
    (signedCompletedValuedTower hn std) (signedCompletedValuedTower_firstField hn std) p β

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeSheetData
