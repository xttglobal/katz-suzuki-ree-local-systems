/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetSplitWire
import Full.ComponentModel.ReeSheetSplitConsts

/-! # Ree assembly input: the split piece of a critical sheet, from its inputs

`reeSheetSplit_piece_of_inputs hn std p β hred I`: the split half of `ReeSheetCharts hn std p β`
for `d = reeSheetData hn std p β`, from `I : SheetSplitInputs red (chosen (some p)) d β` over the
signed completion. The chart is `inputsChart` with `κ = reeResidueConstants (some p)`;
`reduce_self` through `splitSelfTarget_affineData` (residue values `inputs_reduce_Z/W`),
`reduce_other` through `splitOtherTarget_bridge` (`reeSplit_factor_constants`).
-/
noncomputable section
namespace Ree.RationalEquationField
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz
  Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower Ree.ChartImage
  Katz.ComponentModel Ree.ComponentModel Ree.ComponentModel.Assembly Ree.InfinityChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

local instance reeSheetSplitFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {n : ℕ} (hn : 1 ≤ n) (std : Katz.LaurentCompletionTheory)
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "O₁" => (reeSignedCompletion hn std).v.valuationSubring
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "c₀" => signedCompletedConstants hn std
local notation "γ" => signedCompletedValuedTower hn std
local notation "ht" => signedCompletedValuedTower_firstField hn std
local notation "red" => signedCompletedGaussReduction hn std
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero
local notation "M" => scaleExponent n

local instance reeSheetSplitGround : Algebra (LaurentTower.firstField n) L₁ :=
  signedCompletedFirstAlgebra hn std
local instance reeSheetSplitGroundVal : (LaurentTower.firstCoordinateValuation n).HasExtension v₁ :=
  signedCompletedFirst_hasExtension hn std

theorem factorProj_eq_splitProj (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool) :
    factorProj n β p = splitProj n (Ree.LaurentTower.Constants n) p β := by
  cases β <;> rfl

/-- **The split half of `ReeSheetCharts hn std p β`**, from the inputs of the split chart. -/
theorem reeSheetSplit_piece_of_inputs (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool)
    (hred : (reeSheetData hn std p β).F.map (IsLocalRing.residue O₁) = X ^ 2)
    (I : SheetSplitInputs red (originalReeChosenModels hn v₁ c₀ γ ht (some p))
      (reeSheetData hn std p β) β) :
    Nonempty (SplitPiece (signedCompletedChartModels hn std) j₁
      (sheetGeneric (sv).ne_zero (reeSheetData hn std p β)) (some p)
      (factorProj n β p) (factorProj n (!β) p)
      (splitSelfTarget n (reeSignedCompletion hn std) M (reeSheetData hn std p β).F
        (reeSheetData hn std p β).hdeg hred)
      (splitOtherTarget n (reeSignedCompletion hn std) M (reeSheetData hn std p β).F
        (reeSheetData hn std p β).hdeg hred)) := by
  have hself := inputsChart_reduce_self red (originalReeChosenModels hn v₁ c₀ γ ht (some p))
    (reeResidueConstants hn std (some p)) (reeResidueConstants_spec hn std (some p)) (sv).ne_zero I
  have hother := inputsChart_reduce_other red (originalReeChosenModels hn v₁ c₀ γ ht (some p))
    (reeResidueConstants hn std (some p)) (reeResidueConstants_spec hn std (some p)) (sv).ne_zero I
  have hZ := inputs_reduce_Z red (originalReeChosenModels hn v₁ c₀ γ ht (some p))
    (reeResidueConstants hn std (some p)) (reeResidueConstants_spec hn std (some p)) (sv).ne_zero I
  have hW := inputs_reduce_W red (originalReeChosenModels hn v₁ c₀ γ ht (some p))
    (reeResidueConstants hn std (some p)) (reeResidueConstants_spec hn std (some p)) (sv).ne_zero I
  rw [← factorProj_eq_splitProj] at hself hZ hW
  rw [← factorProj_eq_splitProj] at hother
  refine ⟨⟨inputsChart red (originalReeChosenModels hn v₁ c₀ γ ht (some p))
    (reeResidueConstants hn std (some p)) (reeResidueConstants_spec hn std (some p)) (sv).ne_zero I,
    inputsChart_generic red (originalReeChosenModels hn v₁ c₀ γ ht (some p))
      (reeResidueConstants hn std (some p)) (reeResidueConstants_spec hn std (some p)) (sv).ne_zero I,
    hself.trans ?_, hother.trans ?_⟩⟩
  · exact splitSelfTarget_affineData n (reeSignedCompletion hn std) M _ _ hred p β _
      (fun x => RingHom.congr_fun (reeSplit_factor_constants hn std p β) x |>.trans
        (by rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply (Ree.LaurentTower.Constants n)
          (Ree.LaurentTower.Constants n)[X], Polynomial.algebraMap_eq])) hZ hW
  · exact splitOtherTarget_bridge n (reeSignedCompletion hn std) M _ _ hred I.hF' p (!β) _
      (reeSplit_factor_constants hn std p (!β))

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeSheetSplit_piece_of_inputs
