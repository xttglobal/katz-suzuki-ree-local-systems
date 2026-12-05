/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeCuspPiecesOrigin
import Full.ComponentModel.ReeSheetDataChoice

/-! # Ree assembly input: the cusp pieces of the critical sheets

`reeSheetCusp_pieces hn std p β hred : ∀ i ≠ some p, Nonempty (ChartPiece m j₁
(sheetGeneric hs (reeSheetData hn std p β)) i (cuspTarget n C M d.F d.hdeg hred i))`, the cusp half
of `ReeSheetCharts hn std p β` for the chosen sheet data `reeSheetData`.
-/
noncomputable section
namespace Ree.RationalEquationField
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz
  Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower Ree.ChartImage
  Katz.ComponentModel Ree.ComponentModel Ree.ComponentModel.Assembly Ree.InfinityChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

local instance reeCuspSheetFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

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

local instance reeCuspSheetGround : Algebra (LaurentTower.firstField n) L₁ :=
  signedCompletedFirstAlgebra hn std
local instance reeCuspSheetGroundVal : (LaurentTower.firstCoordinateValuation n).HasExtension v₁ :=
  signedCompletedFirst_hasExtension hn std

/-- **The cusp half of `ReeSheetCharts hn std p β`** for `d = reeSheetData hn std p β`. -/
theorem reeSheetCusp_pieces (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool)
    (hred : (reeSheetData hn std p β).F.map (IsLocalRing.residue O₁) = X ^ 2) :
    ∀ i, i ≠ some p → Nonempty (ChartPiece (signedCompletedChartModels hn std) j₁
      (sheetGeneric (sv).ne_zero (reeSheetData hn std p β)) i
      (cuspTarget n (reeSignedCompletion hn std) M (reeSheetData hn std p β).F
        (reeSheetData hn std p β).hdeg hred i)) := by
  intro i hne
  obtain ⟨hs0, hF', chart, hgen, hrd⟩ := reeCriticalCuspChart hn v₁ c₀ γ ht red p i hne
    (reeSheetKummer hn v₁ c₀ γ ht p β) (γ (originalEmbeddedCriticalOrdinate hn γ p))
    (reeCriticalCentre_crit hn γ p) (reeGeometry_scale_div_centre_le_one hn v₁ c₀ γ ht p)
    (reeSheetKummer_sq hn v₁ c₀ γ ht p β) (originalEmbeddedCriticalOrdinate_equation hn γ p)
    (reeResidueConstants hn std i) (reeResidueConstants_spec hn std i)
  refine ⟨⟨chart, ?_, ?_⟩⟩
  · exact reeSheetChartGeneric n (sv : L₁) (sv).ne_zero (reeSheetData hn std p β) _ _ chart hgen
  · refine hrd.trans ?_
    exact cusp_bridge (reeSignedCompletion hn std) M _ _ hred _
      ((algebraMap (Ree.LaurentTower.Constants n)[X]
        (ReeChartResidue n (Ree.LaurentTower.Constants n) i)).comp C) _ rfl

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeSheetCusp_pieces
