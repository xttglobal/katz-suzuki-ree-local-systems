/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeCuspPairsGeneric
import Full.ComponentModel.ReeCuspPiecesResidue
import Full.ComponentModel.ReeBridge
import Full.ComponentModel.ReeAssemblyBuild
import Full.ReeChartImageModel.SignedBase

/-! # Ree assembly input: the cusp pieces of the origin component

`reeOriginCuspPieces hn std p : Nonempty (ChartPiece m j₁ (originGeneric …) (some p)
(cuspTarget … (some p)))` for `m = signedCompletedChartModels hn std`: the cusp half of
`ReeOriginCharts`. Also `reeResidueConstants` (`κ_i = ((Ree.LaurentTower.Constants n)[X] → D_i) ∘ C ∘ e₁`) and
`reeResidueConstants_spec` (the `hκ` of the chosen models), shared with `ReeCuspPiecesSheet`.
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

local instance reeCuspPiecesFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {n : ℕ} (hn : 1 ≤ n) (std : Katz.LaurentCompletionTheory)
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "O₁" => (reeSignedCompletion hn std).v.valuationSubring
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "c₀" => signedCompletedConstants hn std
local notation "γ" => signedCompletedValuedTower hn std
local notation "ht" => signedCompletedValuedTower_firstField hn std
local notation "red" => signedCompletedGaussReduction hn std
local notation "e₁" => eC (reeSignedCompletion hn std)
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero
local notation "M" => scaleExponent n

local instance reeCuspGround : Algebra (LaurentTower.firstField n) L₁ := signedCompletedFirstAlgebra hn std
local instance reeCuspGroundVal : (LaurentTower.firstCoordinateValuation n).HasExtension v₁ :=
  signedCompletedFirst_hasExtension hn std

/-- The residue constants of chart `i`: `κ_i = ((Ree.LaurentTower.Constants n)[X] → D_i) ∘ C ∘ e₁`. -/
abbrev reeResidueConstants (i : ChartLabels n) : IsLocalRing.ResidueField O₁ →+* ReeChartResidue n (Ree.LaurentTower.Constants n) i :=
  ((algebraMap (Ree.LaurentTower.Constants n)[X] (ReeChartResidue n (Ree.LaurentTower.Constants n) i)).comp C).comp e₁

theorem reeResidueConstants_spec (i : ChartLabels n) :
    (canonicalChartModel v₁ c₀ (geometryCentres hn γ i) (geometryScales hn v₁ c₀ γ ht i)
        (OriginalLocalFourierProductAlgebra n (γ (originalClusterS n))) (ReeChartResidue n (Ree.LaurentTower.Constants n) i)
        (signedCompletedConstants_unit hn std) red (originalReeChosenModels hn v₁ c₀ γ ht i)).reduce.comp
      (boundedConstant (c := c₀) (unit := signedCompletedConstants_unit hn std)
        (D := ReeChartResidue n (Ree.LaurentTower.Constants n) i)) =
      (reeResidueConstants hn std i).comp (IsLocalRing.residue O₁) :=
  canonical_reduce_boundedConstant red (originalReeChosenModels hn v₁ c₀ γ ht i)
    (completionResidueEquiv (reeSignedCompletion hn std)) (fun x => by
      obtain ⟨hx, h⟩ := signedCompletedConstants_residue hn std x
      exact ⟨hx, h⟩)

theorem reeOriginPole' : 1 < v₁ (sv : L₁) :=
  geometryChart_pole_value v₁ γ ht

/-- **The cusp pieces of the origin component** (cusp half of `ReeOriginCharts`). -/
theorem reeOriginCuspPieces (p : (FiniteConstants n)ˣ × FiniteConstants n) :
    Nonempty (ChartPiece (signedCompletedChartModels hn std) j₁
      (originGeneric v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole' hn std)) (some p)
      (cuspTarget n (reeSignedCompletion hn std) M _
        (originModel_hF v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole' hn std))
        (originModelPhaseO_reduce v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole' hn std)) (some p))) := by
  obtain ⟨chart, hgen, hred⟩ := reeOriginCuspChart hn v₁ c₀ γ ht red p
    (reeResidueConstants hn std (some p)) (reeResidueConstants_spec hn std (some p))
  refine ⟨⟨chart, ?_, ?_⟩⟩
  · exact reeOriginChartGeneric n (sv : L₁) (sv).ne_zero (reeOriginPole' hn std) _ _ chart hgen
  · refine hred.trans ?_
    exact cusp_bridge (reeSignedCompletion hn std) M _ _
      (originModelPhaseO_reduce v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole' hn std)) _
      ((algebraMap (Ree.LaurentTower.Constants n)[X] (ReeChartResidue n (Ree.LaurentTower.Constants n) (some p))).comp C) _ rfl

/-- **The cusp half of `ReeOriginCharts`.** -/
theorem reeOriginCusp_pieces :
    ∀ p : (FiniteConstants n)ˣ × FiniteConstants n,
    Nonempty (ChartPiece (signedCompletedChartModels hn std) j₁
      (originGeneric v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole' hn std)) (some p)
      (cuspTarget n (reeSignedCompletion hn std) M _
        (originModel_hF v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole' hn std))
        (originModelPhaseO_reduce v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole' hn std)) (some p))) :=
  reeOriginCuspPieces hn std

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeOriginCusp_pieces
