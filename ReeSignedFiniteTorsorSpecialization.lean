/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeAlgebraicChartInjection
import ReeChartEtaleTorsorAction
import ReeSignedAnalyticTests
import FiniteMiedaRestrictionTransport

/-! Ordinary specialization on finite cyclic torsors of the signed Ree charts.
The geometric lift uses only inverse finite étale reduction and passage to the
generic ring. Equality with the map from the coefficient section is proved for
the charts, with the complete cyclic action. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.AnalyticSite
open Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)
local notation "k₀" => LaurentTower.Constants n
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std
local notation "γ" => signedCompletedValuedTower hn std
local notation "ht" => signedCompletedValuedTower_firstField hn std
local notation "par" => (γ (originalClusterS n))⁻¹
local notation "red" => signedCompletedGaussReduction hn std
local notation "model(" i ")" => originalReeChosenModels hn v₁ c₀ γ ht i
local notation "m" => signedCompletedChartModels hn std
local notation "D₀" => ReeChartResidue n k₀
local notation "U₀" => fun i : ChartLabels n => Spec (CommRingCat.of (D₀ i))
local notation "U₁" => signedAlgebraicChart hn std
attribute [local instance] ground groundVal chartFree chartFinite

/-- Stacks Project, Tag 09ZL, applied at the whole kernel of reduction,
for the origin and for every labelled pair of critical charts. -/
theorem signedFiniteEtaleReduction_equivalence (h : HenselianFiniteEtaleEquivalence)
    (i : ChartLabels n) : (finiteEtaleAlong (m i).reduce).IsEquivalence :=
  h _ (canonicalChart_reduce_surj red model(i))
    (boundedChartReduction_henselian red model(i) par
      (signedChartParameter_ne hn std) (signedChartParameter_lt hn std))

variable (ℓ r : ℕ) [Fact ℓ.Prime]

/-- Lift the finite étale cover with its cyclic deck action by the inverse
of reduction, then pass to the generic ring. -/
def signedGenericCyclicLift (h : HenselianFiniteEtaleEquivalence) (i : ChartLabels n)
    (x : FiniteCyclicActionClass ℓ r (D₀ i)) := by
  letI := signedFiniteEtaleReduction_equivalence hn std h i
  exact finiteActionClassMap (finiteEtaleAlong (m i).generic)
    (finiteActionClassMap (finiteEtaleAlong (m i).reduce).inv x)

theorem signedGenericCyclicLift_eq_pullback (h : HenselianFiniteEtaleEquivalence)
    (torsors : FiniteCyclicAffineTorsorRealization ℓ r) (i : ChartLabels n)
    (x : ellAdicFiniteHOne (U₀ i) ℓ r) :
    signedGenericCyclicLift hn std ℓ r h i (torsors.cover (D₀ i) x) =
      torsors.cover _ (ellAdicFiniteCohomologyPullback (signedAlgebraicSpecialFibre hn std i) ℓ r 1 x) := by
  letI := signedFiniteEtaleReduction_equivalence hn std h i
  exact henselian_generic_cyclic_cover (signedAlgebraicSection hn std i) (m i).reduce (m i).generic
    (residueSection_splits red model(i)) torsors x

/-- The classical ordinary specialization functor sends each finite étale
torsor to the generic fibre of its lift. In Hansen's comparison coordinates
this description, together with smooth inversion, implies the special
comparison square used in the signed Mieda diagram. The description of the
functor in the hypothesis makes no choice of section of the reduction map. -/
theorem signedFiniteSpecialSquare_of_torsorSpecialization
    (h : HenselianFiniteEtaleEquivalence) (torsors : FiniteCyclicAffineTorsorRealization ℓ r)
    {V : Type*} [AddCommGroup V] (hansen : schemeChartLevel U₁ ℓ r ≃+ V)
    (ordinary : schemeChartLevel U₀ ℓ r →+ V) (cosp : V →+ schemeChartLevel U₀ ℓ r)
    (inverse : Function.LeftInverse cosp ordinary)
    (lift : ∀ z i, torsors.cover _ (hansen.symm (ordinary z) i) =
      signedGenericCyclicLift hn std ℓ r h i (torsors.cover (D₀ i) (z i))) :
    ∀ z, cosp (hansen (finiteChartPullback (signedAlgebraicSpecialFibre hn std) ℓ r z)) = z := by
  intro z
  have e : hansen.symm (ordinary z) = finiteChartPullback (signedAlgebraicSpecialFibre hn std) ℓ r z := by
    funext i
    apply torsors.cover_injective
    exact (lift z i).trans (signedGenericCyclicLift_eq_pullback hn std ℓ r h torsors i (z i))
  rw [← e, AddEquiv.apply_symm_apply]
  exact inverse z

end Ree.RationalEquationField
