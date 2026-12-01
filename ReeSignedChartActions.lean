/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChosenSemilinear
import ReeSignedChartScalarActions

/-! Specialize the checked semilinear model transition to the signed
inertia action at the marked Laurent point. -/
noncomputable section
namespace Ree.RationalEquationField
open Katz Ree.LaurentTower Ladic Katz.GaussChartSpecialization
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1200
set_option Elab.async false

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)
local notation "C" => reeSignedCompletion hn std
local notation "k₀" => LaurentTower.Constants n
local notation "v₀" => (C).v
local notation "const₀" => signedCompletedConstants hn std
local notation "tower₀" => signedCompletedValuedTower hn std
local notation "ht₀" => signedCompletedValuedTower_firstField hn std
local notation "units₀" => signedCompletedConstants_unit hn std
local notation "red₀" => signedCompletedGaussReduction hn std
local notation "ι" => (C).embed
local notation "sv₀" => signedChartCompleteUnit hn ι
local notation "G" => ReeLaurentAbsoluteGaloisGroup n
local notation "σ" => signedCompletedInertiaLift hn std
local notation "hv" => signedCompletedInertiaLift_isometric hn std
local notation "he" => signedCompletedInertiaLift_extends hn std
local notation "η" => signedChartTameMultiplier hn ι
local notation "hη" => signedChartTameMultiplier_order hn ι

theorem signedCompletedChartTransition (g : G) :
    ∃ t : ChartModelTransition (signedCompletedChartModels hn std),
      t.ambient = signedCompletedChartAmbient hn std g ∧
      t.residual = (signedCompletedTransitionData hn std g).residualAction k₀ := by
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  exact originalReeSemilinearChartTransition hn v₀ const₀ tower₀ ht₀ units₀ red₀
    (σ g) (η g) (hv g) (signedCompletedConstants_fixed hn std g)
    (signedCompletedMultiplier_action hn std g) (hη g)

end Ree.RationalEquationField
