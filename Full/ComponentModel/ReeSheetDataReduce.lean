/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetDataChoice

/-! # The chosen sheet data reduce to `X²`

`reeSheetDataOf_reduce`, `reeSheetData_reduce`: `d.F.map residue = X²` for the chosen sheet data
(from `criticalModelPhaseO_reduce` and the strict `v (b_p / c_p) < 1`).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Ree Ree.LaurentTower Ree.ComponentModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
  [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)

theorem reeSheetDataOf_reduce [Infinite L] (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool) :
    (reeSheetDataOf hn v constants tower ht p β).F.map (IsLocalRing.residue v.valuationSubring) = X ^ 2 :=
  criticalModelPhaseO_reduce v hn _ _ _ (geometryChart_pole_value v tower ht)
    (reeGeometry_centre_value hn v tower ht p) (reeGeometry_scale_sq hn v constants tower ht p)
    (reeCriticalCentre_crit hn tower p) (geometryCriticalScale_normalized hn v constants tower ht p)
    (reeGeometry_scale_div_centre_lt_one hn v constants tower ht p)

end Katz.ComponentModel

namespace Ree.RationalEquationField
open Katz.ComponentModel Ree.LaurentTower Ree.ComponentModel

variable {n : ℕ} (hn : 1 ≤ n) (std : Katz.LaurentCompletionTheory)

theorem reeSheetData_reduce (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool) :
    (reeSheetData hn std p β).F.map
      (IsLocalRing.residue (reeSignedCompletion hn std).v.valuationSubring) = Polynomial.X ^ 2 :=
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  reeSheetDataOf_reduce hn (reeSignedCompletion hn std).v (signedCompletedConstants hn std)
    (signedCompletedValuedTower hn std) (signedCompletedValuedTower_firstField hn std) p β

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeSheetData_reduce
