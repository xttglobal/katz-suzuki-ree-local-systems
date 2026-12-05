/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeCuspPairsGeometry

/-! # Strict size of the critical scale: `v (b_p / c_p) < 1` -/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Ree Ree.LaurentTower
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

include ht in
/-- `v (b_p / c_p) < 1` (strict), with `c_p = geometryCentres (some p)`
(`= embeddedCriticalCentre hn tower p` definitionally). -/
theorem reeGeometry_scale_div_centre_lt_one (p : (FiniteConstants n)ˣ × FiniteConstants n) :
    v ((geometryCriticalScales hn v constants tower ht p : L) / geometryCentres hn tower (some p)) < 1 := by
  rw [map_div₀, reeGeometry_centre_value hn v tower ht p, div_one]
  exact reeGeometry_scale_lt_one hn v constants tower ht p

include ht in
theorem reeGeometry_scale_div_centre_le_one (p : (FiniteConstants n)ˣ × FiniteConstants n) :
    v ((geometryCriticalScales hn v constants tower ht p : L) / geometryCentres hn tower (some p)) ≤ 1 :=
  (reeGeometry_scale_div_centre_lt_one hn v constants tower ht p).le

end Katz.ComponentModel

#print axioms Katz.ComponentModel.reeGeometry_scale_div_centre_lt_one
