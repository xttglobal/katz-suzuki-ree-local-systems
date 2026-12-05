/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeAssemblyStatement
import Full.ComponentModel.ReeCuspPiecesOrigin
import Full.ComponentModel.ReeCuspPiecesSheet
import Full.ComponentModel.ReeSheetDataReduce
import Full.ComponentModel.ReeSheetSplitRee

/-! # The Ree chart inputs, assembled from their pieces

`ReeOriginCharts` is the origin affine piece together with the cusp pieces on the critical charts
(`reeOriginCusp_pieces`). `ReeSheetCharts p β` is the shared sheet data `reeSheetData hn std p β`,
its reduction `reeSheetData_reduce`, the cusp pieces on every other chart (`reeSheetCusp_pieces`)
and the split piece on the critical chart (`reeSheetSplit_piece_of_inputs`). -/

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

local instance reeChartsClosedFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {n : ℕ} (hn : 1 ≤ n) (std : Katz.LaurentCompletionTheory)
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std
local notation "γ" => signedCompletedValuedTower hn std
local notation "ht" => signedCompletedValuedTower_firstField hn std
local notation "red" => signedCompletedGaussReduction hn std

local instance reeChartsClosedGround : Algebra (LaurentTower.firstField n) L₁ :=
  signedCompletedFirstAlgebra hn std
local instance reeChartsClosedGroundVal :
    (LaurentTower.firstCoordinateValuation n).HasExtension v₁ :=
  signedCompletedFirst_hasExtension hn std

local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "m" => signedCompletedChartModels hn std
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero

/-- `ReeOriginCharts` from the origin affine piece. -/
theorem reeOriginCharts_of_affine
    (affine : Nonempty (ChartPiece m j₁
      (originGeneric v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std)) none
      (originAffineTarget n (reeSignedCompletion hn std) (scaleExponent n) _
        (originModel_hF v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std))
        (originModelPhaseO_reduce v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std))))) :
    ReeOriginCharts hn std :=
  ⟨affine, reeOriginCusp_pieces hn std⟩

/-- `ReeSheetCharts p β` from the split-chart inputs on the critical chart `some p`. -/
theorem reeSheetCharts_of_inputs (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool)
    (inputs : SheetSplitInputs red (originalReeChosenModels hn v₁ c₀ γ ht (some p))
      (reeSheetData hn std p β) β) :
    ReeSheetCharts hn std p β :=
  ⟨reeSheetData hn std p β, reeSheetData_reduce hn std p β,
    reeSheetCusp_pieces hn std p β (reeSheetData_reduce hn std p β),
    reeSheetSplit_piece_of_inputs hn std p β (reeSheetData_reduce hn std p β) inputs⟩

/-- The origin affine chart piece; proved as `reeOriginAffineInput_proved` (`ReeOriginAffineProved.lean`). -/
def ReeOriginAffineInput : Prop :=
  Nonempty (ChartPiece m j₁
    (originGeneric v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std)) none
    (originAffineTarget n (reeSignedCompletion hn std) (scaleExponent n) _
      (originModel_hF v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std))
      (originModelPhaseO_reduce v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std))))

/-- The split-chart inputs on every critical chart and sheet; proved as `reeSplitInputs_proved`
(`ReeSplitGeneratorProof.lean`). -/
def ReeSplitInputs : Prop :=
  ∀ (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool),
    Nonempty (SheetSplitInputs red (originalReeChosenModels hn v₁ c₀ γ ht (some p))
      (reeSheetData hn std p β) β)

/-- The Ree chart inputs from the origin affine piece and the split-chart inputs. -/
theorem reeCharts_of_inputs (affine : ReeOriginAffineInput hn std)
    (inputs : ReeSplitInputs hn std) :
    ReeOriginCharts hn std ∧ ∀ p β, ReeSheetCharts hn std p β :=
  ⟨reeOriginCharts_of_affine hn std affine,
    fun p β => reeSheetCharts_of_inputs hn std p β (inputs p β).some⟩

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeCharts_of_inputs
#print axioms Ree.RationalEquationField.reeOriginCharts_of_affine
#print axioms Ree.RationalEquationField.reeSheetCharts_of_inputs
