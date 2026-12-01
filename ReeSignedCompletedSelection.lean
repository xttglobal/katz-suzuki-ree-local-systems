/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedSelectedConstruction
import ReeSignedCompletedNaturality

/-! The selected comparison and its named naturality witness. -/

noncomputable section
namespace Ree.RationalEquationField
open Ladic Ree.LaurentTower Katz Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

theorem signedCompletedSelection {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
    (properUnion : FiniteCoproductProper) (nearby : SmoothNearbyCyclesComparison)
    (rank : OnePoleArtinSchreierCompactHOne ℓ (primeCoefficientField 3 ℓ))
    (union : FiniteDisjointCompactHOne (primeCoefficientField 3 ℓ)) :
    ∃ S : SignedSelectedComparison hn (reeSignedCompletion hn std).embed ℓ (LaurentTower.Constants n),
      SignedCompletedNaturality hn std ℓ S :=
  signedSelectedComparison_exists hn std ℓ properUnion nearby rank union

end Ree.RationalEquationField
