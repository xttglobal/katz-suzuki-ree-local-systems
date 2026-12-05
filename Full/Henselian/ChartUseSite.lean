/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Henselian.Complete
import ReeSignedFiniteTorsorSpecialization

/-!
# Stacks 09ZL at the library's use sites, proved

The only uses of `HenselianFiniteEtaleEquivalence` in the library go through
`Ree.RationalEquationField.signedFiniteEtaleReduction_equivalence`, i.e. through the reduction
map `(canonicalChartModel …).reduce` of a Gauss chart. That reduction has a ring section
(`residueSection_splits`), its source is adically complete for the chart uniformizer
(`boundedChart_complete`), and its kernel lies between the uniformizer ideal and its radical.
So the equivalence holds outright:

* `Katz.Henselian.canonicalChart_finiteEtale_isEquivalence` (every Gauss chart model);
* `Ree.RationalEquationField.signedFiniteEtaleReduction_equivalence_proved` (the Ree charts,
  same conclusion as `signedFiniteEtaleReduction_equivalence`, no hypothesis).
-/

namespace Katz.Henselian
open Polynomial Katz.GaussChartSpecialization

variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D]

/-- Stacks 09ZL for the reduction of a Gauss chart model: base change along the reduction map
is an equivalence of categories of finite étale algebras. -/
theorem canonicalChart_finiteEtale_isEquivalence (red : GaussSectionReduction v c unit)
    (model : ChartModelEquiv v c a r A D) (π : L) (nz : π ≠ 0) (small : v π < 1) :
    (finiteEtaleAlong (canonicalChartModel v c a r A D unit red model).reduce).IsEquivalence := by
  letI := boundedChart_complete v c unit D π nz small
  exact finiteEtaleAlong_isEquivalence_of_split _ _ (residueSection_splits red model)
    (boundedChartReduction_henselian red model π nz small)
    (finiteIdempotentLifting_of_isAdicComplete _ _
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (canonicalChart_uniformizer_reduces red model π small)))
      (canonicalChart_ker_le_radical red model π nz small))

end Katz.Henselian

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
attribute [local instance] ground groundVal chartFree chartFinite

/-- `signedFiniteEtaleReduction_equivalence` without its `HenselianFiniteEtaleEquivalence`
hypothesis. -/
theorem signedFiniteEtaleReduction_equivalence_proved (i : ChartLabels n) :
    (finiteEtaleAlong (m i).reduce).IsEquivalence :=
  Katz.Henselian.canonicalChart_finiteEtale_isEquivalence red model(i) par
    (signedChartParameter_ne hn std) (signedChartParameter_lt hn std)

end Ree.RationalEquationField

#print axioms Katz.Henselian.canonicalChart_finiteEtale_isEquivalence
#print axioms Ree.RationalEquationField.signedFiniteEtaleReduction_equivalence_proved
#print axioms Katz.Henselian.finiteEtaleAlong_isEquivalence_of_split
#print axioms Katz.Henselian.henselianFiniteEtaleEquivalence_of
