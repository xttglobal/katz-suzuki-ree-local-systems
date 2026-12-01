/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeAlgebraicChartMaps
import ReeGaussianChartSource
import Ladic.QuadraticASGaussianAffineDedekind

/-! The full proper residue curve is detected by the ordinary charts as soon
as each reduced affine chart is detected on its generic fibre. The first
step uses detection by the open of every Gaussian sheet, already proved on
finite cohomology. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {I : Type} {U Z : I → Scheme.{0}} {P : Scheme.{0}} (g : ∀ i, U i ⟶ Z i) (j : ∀ i, Z i ⟶ P)
    (f : ∀ i, U i ⟶ P) (fac : ∀ i, f i = g i ≫ j i) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)

include fac in
theorem schemeChartFamily_injective
    (joint : ∀ x : ellAdicFiniteHOne P ℓ r, (∀ i, ellAdicFiniteCohomologyPullback (j i) ℓ r 1 x = 0) → x = 0)
    (indiv : ∀ i, Function.Injective (ellAdicFiniteCohomologyPullback (g i) ℓ r 1)) :
    Function.Injective (schemeChartRestriction f ℓ r) := by
  intro x y h
  apply sub_eq_zero.mp
  apply joint
  intro i
  apply indiv i
  rw [map_zero,← ellAdicFiniteHOnePullback_comp,← fac,map_sub,sub_eq_zero]
  exact congrFun h i
end Katz.FiniteCoefficients

namespace Ree.LaurentTower
open Ladic
set_option backward.isDefEq.respectTransparency false
theorem reeChartResidue_isReduced (n : ℕ) (k : Type) [Field k] [CharP k 3] (i : ChartLabels n) :
    IsReduced (ReeChartResidue n k i) := by
  cases i with
  | none => exact isReduced_of_injective (originResidueGaussianEquiv k).toRingHom (originResidueGaussianEquiv k).injective
  | some _ => exact inferInstanceAs (IsReduced (QuadraticASCurveAlgebra k × QuadraticASCurveAlgebra k))
end Ree.LaurentTower

namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 100000
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "k₀" => LaurentTower.Constants n
local notation "D₀" => ReeChartResidue n k₀
local notation "j₀" => reeResidueOpen n k₀

def signedAlgebraicSpecialFibre (i : ChartLabels n) :
    signedAlgebraicChart hn std i ⟶ Spec (CommRingCat.of (D₀ i)) :=
  signedAlgebraicGenericFibre hn std i ≫ signedAlgebraicConstantSection hn std i

theorem signedAlgebraicSpecialMap_injective [NeZero (ℓ : k₀)] (r : ℕ)
    (indiv : ∀ i, Function.Injective (ellAdicFiniteCohomologyPullback (signedAlgebraicSpecialFibre hn std i) ℓ r 1)) :
    Function.Injective (schemeChartRestriction (signedAlgebraicSpecialMap hn std) ℓ r) := by
  apply schemeChartFamily_injective (signedAlgebraicSpecialFibre hn std) (algebraicResidueInclusion j₀)
  · intro i
    rw [signedAlgebraicSpecialMap_factor,signedAlgebraicSpecialFibre,Category.assoc]
  · exact signedResidueAlgebraicCharts_joint (n := n) ℓ r
  · exact indiv

end Ree.RationalEquationField
