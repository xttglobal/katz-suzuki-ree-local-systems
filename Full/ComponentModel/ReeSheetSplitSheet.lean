/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetSplitInputs

/-! # The critical sheet phase vanishes at the sheet centre

`criticalSheetData_coeff_zero`: `(criticalSheetData …).F.coeff 0 = 0` (the `hF0` of
`SheetSplitInputs`).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
  Ree Ree.LaurentTower Ree.ComponentModel Ree.ChartImage
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

/-! ## The phase vanishes at the sheet centre -/

theorem criticalModelPhase_coeff_zero {K : Type} [Field K] (n : ℕ) (s c b : K) :
    (criticalModelPhase n s c b).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, criticalModelPhase, eval_comp, criticalSheetSubst, quadraticChartPhase]
  simp

theorem criticalSheetData_coeff_zero {L : Type} [Field L] [CharP L 3] [Infinite L]
    {v : Valuation L NNReal} {n : ℕ} {s : L} (hn : 1 ≤ n) (c b z y : L) (hs : 1 < v s)
    (hc : v c = 1) (hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2))
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * b ^ 2 = -1) (hε : v (b / c) ≤ 1)
    (hz : z ^ 2 = s * c) (hy : y ^ 3 - y = (descentPhase n s).eval c) :
    (criticalSheetData hn c b z y hs hc hb hcrit hquad hε hz hy).F.coeff 0 = 0 := by
  have h := congrArg (fun P => P.coeff 0) (criticalModelPhaseO_map v hn s c b hs hc hb hcrit hquad hε)
  simp only [coeff_map, criticalModelPhase_coeff_zero] at h
  exact Subtype.ext h

end Katz.ComponentModel

#print axioms Katz.ComponentModel.criticalSheetData_coeff_zero
