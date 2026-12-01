/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianBigEtaleDetection
import ReeGaussianResidueLevels
import ReeGaussianSmoothOrdinary
import ReeSignedAnalyticTests
import ReeGaussianChartFamily

/-! Injectivity on the special side of the signed Ree comparison. Every
chart restriction is geometric on the analytic tests. After smooth ordinary
specialization on individual charts, the algebraic assertion is the proved
Gaussian open restriction, transported through the same torsors. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
open Katz Katz.Affinoid Katz.Affinoid.TatePair Katz.AnalyticSite Katz.FiniteCoefficients
open Katz.GaussChartSpecialization Ree.LaurentTower Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "k₀" => LaurentTower.Constants n
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std
local notation "γ" => signedCompletedValuedTower hn std
local notation "s₁" => (γ (originalClusterS n))
local notation "par" => (s₁)⁻¹
attribute [local instance] ground groundVal chartFree chartFinite
local notation "ht" => signedCompletedValuedTower_firstField hn std
local notation "red" => signedCompletedGaussReduction hn std
local notation "model(" i ")" => originalReeChosenModels hn v₁ c₀ γ ht i
local notation "D" => ReeChartResidue n k₀
local notation "P" => reeResidueProper n k₀
local notation "j₀" => reeResidueOpen n k₀
local notation "nz" => signedChartParameter_ne hn std
local notation "small" => signedChartParameter_lt hn std
local notation "V" => signedAnalyticChart hn std
local notation "K(" A ")" => Scheme.etaleTopology.over A
local notation "U(" i ")" => Spec (CommRingCat.of (D i))
local notation "comp(" i ")" => Spec.map (CommRingCat.ofHom (Pi.evalRingHom D i))
local notation "j(" i ")" => (comp(i) ≫ j₀)
local notation "G(" i ")" => ordinarySpecializationBasis red (model(i)) par nz small
local notation "J(" i ")" => TatePair.etaleTopology ((V) i)
local notation "Λ(" r ")" => AddCommGrpCat.of (ULift.{1} (ZMod (ℓ^r)))
variable [hnz : NeZero (ℓ : LaurentTower.Constants n)]

local instance componentOpen (i : ChartLabels n) : IsOpenImmersion comp(i) := by
  let R := fun i : ChartLabels n => CommRingCat.of (D i)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i => R i) i)))
  rw [← ι_sigmaSpec R i]
  infer_instance

include hnz in
theorem signedResidueAlgebraicCharts_joint (r : ℕ) (x : ellAdicFiniteHOne P ℓ r)
    (zero : ∀ i, ellAdicFiniteCohomologyPullback j(i) ℓ r 1 x = 0) : x = 0 := by
  apply @reeResidueOpen_finiteHOne_injective n (LaurentTower.Constants n) _ _ _ ℓ _ hnz r
  rw [map_zero]
  apply finiteSpecProduct_joint_zero (fun i : ChartLabels n => CommRingCat.of (D i)) ℓ r 1
  intro i
  exact (finiteOpen_comp_zero_iff comp(i) j₀ ℓ r 1 x).mp (zero i)

def signedSpecialToAffine (i : ChartLabels n) :
    (Neighborhood (signedAnalyticChart hn std i))ᵒᵖ ⥤ Over (Spec (.of (ReeChartResidue n (LaurentTower.Constants n) i))) :=
  ordinarySpecializationBasis red (model(i)) par nz small

variable (lift : ∀ i : ChartLabels n, (signedSpecialToAffine hn std i).IsCocontinuous
  (TatePair.etaleTopology (signedAnalyticChart hn std i))
  (Scheme.etaleTopology.over (Spec (.of (ReeChartResidue n (LaurentTower.Constants n) i)))))
include lift in
theorem signedSpecialProperLift (i : ChartLabels n) : (signedSpecialToProper hn std i).IsCocontinuous J(i) K(P) := by
  exact chartOpenFactor_cocontinuous V P (fun i : ChartLabels n => U(i)) (fun i => j(i)) (signedSpecialToAffine hn std) lift i

include hnz lift in
theorem signedSpecialChartLevel_injective (smooth : SmoothFormalOrdinaryComparison ℓ) (r : ℕ) :
    Function.Injective (nativeChartLevel V ℓ P (signedSpecialToProper hn std) (signedSpecialProperLift hn std lift) r) := by
  apply nativeChartFamily_injective V P (fun i : ChartLabels n => U(i)) (fun i => j(i)) (signedSpecialToAffine hn std) lift ℓ r
    (signedResidueAlgebraicCharts_joint (n := n) ℓ r)
  intro i
  let charts := originalReeSmoothConstantCharts hn v₁ c₀ γ ht (signedCompletedConstants_unit hn std)
    ⟨(reeSignedCompletion hn std).residue,signedCompletedConstants_residue hn std⟩
  letI : (ordinarySpecializationBasis red (model(i)) par nz small).IsCocontinuous J(i) K(U(i)) := lift i
  exact (smooth red (model(i)) par nz small (charts.residueSmooth i) (h := lift i) r 1).injective

include hnz lift in
theorem signedSpecialChartRational_injective (smooth : SmoothFormalOrdinaryComparison ℓ) :
    Function.Injective (nativeChartRational V ℓ P (signedSpecialToProper hn std) (signedSpecialProperLift hn std lift)) :=
  ordinaryChartRational_injective ℓ _ _ (signedSpecialChartLevel_injective hn std ℓ lift smooth)

end Ree.RationalEquationField
