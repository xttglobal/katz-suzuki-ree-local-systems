/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedCompletedModels
import ReeGeometryFibre
import ReeResidueCompactification
import ChartProperRestrictionMaps

/-! The two restriction functors on every affinoid étale test above the
signed Ree parameter. The pseudouniformizer is the inverse of the
explicit pole of the Fourier coordinate. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.Affinoid Katz.Affinoid.TatePair
open Katz.GaussChartSpecialization Ree.LaurentTower
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4500
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "k₀" => LaurentTower.Constants n
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std
local notation "e₀" => (reeSignedCompletion hn std).embed
local notation "sv" => signedChartCompleteUnit hn e₀
local notation "γ" => signedCompletedValuedTower hn std
local notation "s₁" => (γ (originalClusterS n))
local notation "par" => (s₁)⁻¹
local instance ground : Algebra (LaurentTower.firstField n) L₁ := signedCompletedFirstAlgebra hn std
local instance groundVal : (LaurentTower.firstCoordinateValuation n).HasExtension v₁ := signedCompletedFirst_hasExtension hn std
local notation "ht" => signedCompletedValuedTower_firstField hn std
local notation "red" => signedCompletedGaussReduction hn std
local notation "model(" i ")" => originalReeChosenModels hn v₁ c₀ γ ht i
local notation "D₀" => ReeChartResidue n k₀
local instance chartFree (i : ChartLabels n) : Module.Free (Polynomial k₀) (D₀ i) := by
  cases i with
  | none => exact inferInstanceAs (Module.Free (Polynomial k₀) (OriginResidue k₀))
  | some i => exact inferInstanceAs (Module.Free (Polynomial k₀) (CriticalResidue k₀))
local instance chartFinite (i : ChartLabels n) : Module.Finite (Polynomial k₀) (D₀ i) := by
  cases i with
  | none => exact inferInstanceAs (Module.Finite (Polynomial k₀) (OriginResidue k₀))
  | some i => exact inferInstanceAs (Module.Finite (Polynomial k₀) (CriticalResidue k₀))
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero
local notation "j₀" => reeResidueOpen n k₀
theorem signedChartParameter_ne : par ≠ 0 :=
  inv_ne_zero (show s₁ ≠ 0 from (sv).ne_zero)
theorem signedChartParameter_lt : v₁ par < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ (geometryChart_pole_value v₁ γ ht)
local notation "nz" => signedChartParameter_ne hn std
local notation "small" => signedChartParameter_lt hn std
def signedAnalyticChart (i : ChartLabels n) : TatePair.{0} :=
  completedChartPair red (model(i)) par nz small

def signedSpecialToProper (i : ChartLabels n) :
    (TatePair.Neighborhood (signedAnalyticChart hn std i))ᵒᵖ ⥤ Over (reeResidueProper n k₀) :=
  let V := signedAnalyticChart hn std i
  let b := genericIntoPlus red (model(i)) par nz small
  let unif := chartUniformizer v₁ c₀ (signedCompletedConstants_unit hn std) (D₀ i) par small
  let s := residueSection (v := v₁) (c := c₀) (unit := signedCompletedConstants_unit hn std) (D := D₀ i)
  formalReductionOnBasis V b unif s ⋙ Over.map (Spec.map (CommRingCat.ofHom (Pi.evalRingHom D₀ i)) ≫ j₀)

def signedGenericToProper (i : ChartLabels n) :
    (TatePair.Neighborhood (signedAnalyticChart hn std i))ᵒᵖ ⥤ Over (InfinityChart.gluedCurve n (sv : L₁) (sv).ne_zero) :=
  genericOnBasis (signedAnalyticChart hn std i) ((signedCompletedChartModels hn std i).restrict) ⋙ Over.map j₁

end Ree.RationalEquationField
