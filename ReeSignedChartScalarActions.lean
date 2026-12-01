/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSemilinearData
import ReeSignedCompletedModels
import ReeSignedCentralScalars
import ReeSignedKernelScalars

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

theorem signedCompletedMultiplier_action (g : G) :
    σ g (tower₀ (originalClusterS n)) = (η g : (C).L) * tower₀ (originalClusterS n) :=
  signedChartTameMultiplier_action hn ι g (σ g) (he g)

/-- The semilinear ring automorphism on the signed Fourier product. -/
def signedCompletedChartAmbient (g : G) :
    OriginalLocalFourierProductAlgebra n (sv₀ : (C).L) ≃+*
      OriginalLocalFourierProductAlgebra n (sv₀ : (C).L) :=
  originalGeometryProductRingAction n (σ g) sv₀ (η g)
    (signedCompletedMultiplier_action hn std g) (hη g)

/-- Use one chosen label and sign packet throughout the cohomology argument. -/
def signedCompletedTransitionData (g : G) : ReeTransitionData n := by
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  exact originalReeSemilinearData hn v₀ const₀ tower₀ ht₀ (σ g) (η g) (hv g)
    (signedCompletedMultiplier_action hn std g) (hη g)

private def signedCompletedTransitionData_spec (g : G) := by
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  exact originalReeSemilinearData_spec hn v₀ const₀ tower₀ ht₀ (σ g) (η g) (hv g)
    (signedCompletedMultiplier_action hn std g) (hη g)

local notation "d" => signedCompletedTransitionData hn std

theorem signedCompletedTransition_origin (g : G) :
    (((η g) ^ ((q n - 1) / 2) : (C).Lˣ) : (C).L) =
      (if (d g).originSign then -1 else 1) ∧
    (d g).originShift = 0 :=
  ⟨(signedCompletedTransitionData_spec hn std g).1, (signedCompletedTransitionData_spec hn std g).2.1⟩

theorem signedCompletedTransition_kernel (g : G) (hker : reeLaurentInertiaQuotient n g = 1)
    (i : ReeCriticalLabel n) :
    (d g).criticalPerm i = i ∧ (d g).transverseSign i = (d g).sheetSign i ∧ (d g).cubicShift i = 0 := by
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  let p := (signedCompletedTransitionData_spec hn std g).2.2.2 i
  have h := signedChartCriticalKernelScalar hn ι v₀ const₀ ht₀ g (σ g) (he g) hker i ((d g).criticalPerm i)
    ((d g).transverseSign i) ((d g).sheetSign i) ((d g).cubicShift i) p.1 p.2.1 p.2.2.1 p.2.2.2.1
  exact ⟨h.1.symm, h.2⟩

theorem signedCompletedTransition_central :
    ∃ (c : FiniteConstants n) (g : G) (i : ReeCriticalLabel n),
      reeLaurentInertiaQuotient n g = borelWild n (ThreeGroup.central c) ∧ (d g).cubicShift i ≠ 0 := by
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  let i : ReeCriticalLabel n := (1, 0)
  obtain ⟨c, g, hg, ht⟩ := signedChartCriticalCentralOrdinate_one hn ι σ he i
  let p := (signedCompletedTransitionData_spec hn std g).2.2.2 i
  exact ⟨c, g, i, hg, (signedChartCentralScalar hn ι c g (σ g) (he g) hg i
    ((d g).criticalPerm i) ((d g).cubicShift i) p.1 p.2.2.2.1 ht).2⟩

end Ree.RationalEquationField
