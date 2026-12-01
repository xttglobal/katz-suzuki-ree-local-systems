/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedSelectedComparison
import ReeSignedCompletedModels

/-! Naturality of the full comparison on the chosen signed charts. -/

noncomputable section
namespace Ree.RationalEquationField
open Katz Katz.GaussChartSpecialization Ladic Ree.LaurentTower
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)
  (ℓ : ℕ) [Fact ℓ.Prime]

abbrev SignedCompletedNaturality
    (S : SignedSelectedComparison hn (reeSignedCompletion hn std).embed ℓ (LaurentTower.Constants n)) : Prop :=
  let s := signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
  UniformChartHOneNaturality (primeCoefficientField 3 ℓ) (signedCompletedChartModels hn std)
    (reeResidueOpen n (LaurentTower.Constants n)) (originalGeometryFibreOpen n (s : (reeSignedCompletion hn std).L) s.ne_zero)
    S.whole.toLinearMap

end Ree.RationalEquationField
