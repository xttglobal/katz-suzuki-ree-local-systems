/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedValuedClosure
import ReeChosenChartModels

/-! The canonical family of bounded models over the signed completed point. -/

noncomputable section
namespace Ree.RationalEquationField
open Katz Katz.GaussChartSpecialization Ladic Ree.LaurentTower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)

/-- The integral and generic rings are those of the chosen signed chart
models over the one completed Laurent closure. -/
abbrev signedCompletedChartModels := by
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  let v := (reeSignedCompletion hn std).v
  let constants := signedCompletedConstants hn std
  let tower := signedCompletedValuedTower hn std
  let ht := signedCompletedValuedTower_firstField hn std
  exact fun i : ChartLabels n => canonicalChartModel v constants
    (geometryCentres hn tower i) (geometryScales hn v constants tower ht i)
    (OriginalLocalFourierProductAlgebra n (tower (originalClusterS n)))
    (ReeChartResidue n (LaurentTower.Constants n) i)
    (signedCompletedConstants_unit hn std) (signedCompletedGaussReduction hn std)
    (originalReeChosenModels hn v constants tower ht i)

end Ree.RationalEquationField
