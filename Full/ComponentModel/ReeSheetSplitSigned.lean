/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetSplitSignedChosen
import Full.ComponentModel.ReeChartsClosed
import Full.ComponentModel.ReeSheetSplitSignedValues

/-! # The split-chart inputs over the signed completion

`reeSplitInputs_of_generator hgen : ReeSplitInputs hn std`: for every critical label `p` and sheet
`β`, the inputs
`SheetSplitInputs red (originalReeChosenModels hn v₁ c₀ γ ht (some p)) (reeSheetData hn std p β) β`,
the instance of `sheetSplitInputs_chosen` at the signed completion, with the residue values of
`ReeSheetSplitSignedValues.lean`. The hypothesis `hgen` is the literal statement of
`CriticalFactorGenerator v₁ c₀`, the generator value of the critical Gaussian factor in the library;
`reeSplitInputs_proved` (`ReeSplitGeneratorProof.lean`) supplies it. It is stated literally, not as
`CriticalFactorGenerator` or `CriticalFactorGeneratorAll`, because unfolding the cast in the kernel
does not finish (`HYPOTHESES.md` §4).
-/
noncomputable section
namespace Ree.RationalEquationField
open Polynomial Ladic Katz Katz.GaussChartSpecialization Ree.LaurentTower Katz.ComponentModel
  Ree.ComponentModel
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} (hn : 1 ≤ n) (std : Katz.LaurentCompletionTheory)
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std
local notation "γ" => signedCompletedValuedTower hn std
local notation "ht" => signedCompletedValuedTower_firstField hn std
local notation "red" => signedCompletedGaussReduction hn std

local instance reeSplitSignedGround : Algebra (LaurentTower.firstField n) L₁ :=
  signedCompletedFirstAlgebra hn std
local instance reeSplitSignedGroundVal :
    (LaurentTower.firstCoordinateValuation n).HasExtension v₁ :=
  signedCompletedFirst_hasExtension hn std

/-- **The split-chart inputs over the signed completion**, from the generator value of the
critical Gaussian factor. -/
theorem reeSplitInputs_of_generator
    (hgen : letI : Algebra (Ree.LaurentTower.Constants n)[X] (unitGaussCompletion v₁) :=
        ((polynomialUnitGaussEmbedding v₁).comp (Polynomial.mapRingHom c₀)).toAlgebra
      criticalGaussianFactor v₁ c₀
          ((1 : unitGaussCompletion v₁) ⊗ₜ[(Ree.LaurentTower.Constants n)[X]]
            primeASGenerator 3 (X ^ 2 : (Ree.LaurentTower.Constants n)[X])) =
        primeASGenerator 3 (polynomialUnitGaussEmbedding v₁ (X ^ 2))) :
    ReeSplitInputs hn std := fun p β =>
  ⟨sheetSplitInputs_chosen hn v₁ c₀ γ ht red p (chosenResidueValues hn v₁ c₀ γ ht red p hgen) β⟩

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeSplitInputs_of_generator