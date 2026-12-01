/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlgebraicChartReductionAction
import ReeFiniteChartRecovery
import GaussChartEtaleLevels

/-! Ordinary scheme charts of the original curve over the signed
Laurent completion. The special map is induced by the constant
coefficient section of the integral model; it lifts finite étale
torsors from the reduction before passage to the generic ring. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {A T B D : Type} [CommRing A] [CommRing T] [CommRing B] [CommRing D]
abbrev modelGenericScheme (_m : ChartModelAlgebras A T B D) : Scheme.{0} := Spec (CommRingCat.of T)
abbrev modelIntegralScheme (_m : ChartModelAlgebras A T B D) : Scheme.{0} := Spec (CommRingCat.of B)
def modelClosedFibreMap (m : ChartModelAlgebras A T B D) : Spec (CommRingCat.of D) ⟶ modelIntegralScheme m :=
  Spec.map (CommRingCat.ofHom m.reduce)
def modelGenericFibreMap (m : ChartModelAlgebras A T B D) : modelGenericScheme m ⟶ modelIntegralScheme m :=
  Spec.map (CommRingCat.ofHom m.generic)
end Katz.GaussChartSpecialization

namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.GaussChartSpecialization Ree.LaurentTower
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)
local notation "k₀" => LaurentTower.Constants n
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std
local notation "cunit" => signedCompletedConstants_unit hn std
local notation "m" => signedCompletedChartModels hn std
local notation "D₀" => ReeChartResidue n k₀
local notation "j₀" => reeResidueOpen n k₀
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero

def signedAlgebraicChart (i : ChartLabels n) : Scheme.{0} :=
  @modelGenericScheme _ _ _ _ _ _ _ _ (m i)

def signedAlgebraicIntegralChart (i : ChartLabels n) : Scheme.{0} :=
  @modelIntegralScheme _ _ _ _ _ _ _ _ (m i)

def signedAlgebraicReduction (i : ChartLabels n) : Spec (CommRingCat.of (D₀ i)) ⟶ signedAlgebraicIntegralChart hn std i :=
  @modelClosedFibreMap _ _ _ _ _ _ _ _ (m i)

def signedAlgebraicGenericFibre (i : ChartLabels n) : signedAlgebraicChart hn std i ⟶ signedAlgebraicIntegralChart hn std i :=
  @modelGenericFibreMap _ _ _ _ _ _ _ _ (m i)

def signedAlgebraicSection (i : ChartLabels n) :=
  residueSection (v := v₁) (c := c₀) (unit := cunit) (D := D₀ i)

def signedAlgebraicSpecialMap (i : ChartLabels n) : signedAlgebraicChart hn std i ⟶ reeResidueProper n k₀ :=
  algebraicSpecialMap m (signedAlgebraicSection hn std) j₀ i

def signedAlgebraicGenericMap (i : ChartLabels n) : signedAlgebraicChart hn std i ⟶ InfinityChart.gluedCurve n (sv : L₁) (sv).ne_zero :=
  algebraicGenericMap m j₁ i
def signedAlgebraicConstantSection (i : ChartLabels n) : signedAlgebraicIntegralChart hn std i ⟶ Spec (CommRingCat.of (D₀ i)) :=
  Spec.map (CommRingCat.ofHom (signedAlgebraicSection hn std i))

theorem signedAlgebraicSpecialMap_factor (i : ChartLabels n) :
    signedAlgebraicSpecialMap hn std i = signedAlgebraicGenericFibre hn std i ≫ signedAlgebraicConstantSection hn std i ≫
      algebraicResidueInclusion j₀ i := rfl

end Ree.RationalEquationField
