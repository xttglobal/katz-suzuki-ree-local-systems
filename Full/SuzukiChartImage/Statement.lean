/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGeometricSpecialization
import AlgebraicChartReductionAction
import GaussChartEtaleLevels

/-! # The Suzuki algebraic chart image

Ordinary scheme charts of the outer Suzuki Witt cover over a complete
algebraically closed valued field `Ω`, modelled on the Ree charts
`Ree.RationalEquationField.signedAlgebraicChart`, `signedAlgebraicSpecialMap`
and `signedAlgebraicGenericMap` (`ReeAlgebraicChartMaps.lean`).

For each residue label `z : (SuzukiField n)ˣ` the chart is the spectrum of the
generic chart ring `T_z = finitePullback …` of the canonical constant chart
model. It carries

* a *special map* `T_z → P₀`: genericize to the bounded ring `B_z`, use the
  constant section `D_z → B_z` (`residueSection`), and include the residue Witt
  curve `Spec D_z` into the disjoint union `P₀` of the proper residue curves
  (`outerResidueOpen`);
* a *generic map* `T_z → Q`: restrict from the outer geometric Witt algebra
  `A = OuterGeometricAlgebra n Ω` and then map `Spec A → Q` by a given morphism
  `j₁` (normally an open immersion into a proper `Ω`-curve).

The statement `SuzukiAlgebraicChartImage` is the Suzuki form of the paper's
simultaneous restriction lemma (the Ree statement is
`Ree.RationalEquationField.SignedAlgebraicChartImage`,
`ReeAlgebraicProperSpecialization.lean`): every finite-coefficient class on
the proper residue curves, restricted to all charts at once, is the chart
restriction of a single class on the generic curve.

This file contains only definitions; the proofs about them are in `Full/SuzukiChartImage/`,
`Full/SuzukiEndpoint/` and `Full/ComponentModel/`.
-/
noncomputable section
namespace Suzuki.ChartImage
open CategoryTheory AlgebraicGeometry Ladic Katz.FiniteCoefficients Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})

/-- The canonical constant chart models of the outer Suzuki cover over `Ω`,
one for each residue label, built from the selected comparisons over the
common chart field. These are the models used by
`Suzuki.OuterSpace.comparison`. -/
abbrev suzukiChartModels :=
  fun z : (SuzukiField n)ˣ => canonicalChartModel w (outerGeometricConstants n)
    (outerGeometricCentre n hn z) (outerGeometricScale n)
    (OuterGeometricAlgebra n Ω) (OuterSpecialAlgebra n z)
    (outerGeometricSmoothCharts n w extendsValue hn (selectedOuterChartEquiv n hn) dense).constantsUnit
    (outerGeometricGaussReduction n w extendsValue hn (selectedOuterChartEquiv n hn) dense)
    (outerGeometricChartEquiv n w (extendsValue := extendsValue) hn z (selectedOuterChartEquiv n hn z))

/-- The constant section `D_z → B_z` of the reduction of the bounded chart
ring (`residueSection`, split by `residueSection_splits`). -/
abbrev suzukiChartSection (z : (SuzukiField n)ˣ) :=
  residueSection (v := w) (c := outerGeometricConstants n)
    (unit := (outerGeometricSmoothCharts n w extendsValue hn (selectedOuterChartEquiv n hn) dense).constantsUnit)
    (D := OuterSpecialAlgebra n z)

/-- The generic chart spectrum `Spec T_z`. -/
abbrev suzukiAlgebraicChart (z : (SuzukiField n)ˣ) : Scheme.{0} :=
  Spec (CommRingCat.of (finitePullback w (outerGeometricCentre n hn z) (outerGeometricScale n)
    (OuterGeometricAlgebra n Ω)))

/-- The special chart map `Spec T_z → Spec B_z → Spec D_z → P₀`, where `P₀` is
the disjoint union of the proper residue curves. -/
def suzukiAlgebraicSpecialMap (z : (SuzukiField n)ˣ) :
    suzukiAlgebraicChart n hn w z ⟶ outerResidueCompactification n :=
  algebraicSpecialMap (suzukiChartModels n hn w extendsValue dense)
    (suzukiChartSection n hn w extendsValue dense) (outerResidueOpen n) z

/-- The generic chart map `Spec T_z → Spec A → Q` for a given map `j₁` out of
the outer geometric affine curve. -/
def suzukiAlgebraicGenericMap {Q : Scheme.{0}}
    (j₁ : Spec (CommRingCat.of (OuterGeometricAlgebra n Ω)) ⟶ Q) (z : (SuzukiField n)ˣ) :
    suzukiAlgebraicChart n hn w z ⟶ Q :=
  algebraicGenericMap (suzukiChartModels n hn w extendsValue dense) j₁ z

/-- **Suzuki algebraic chart image** (Suzuki form of the paper's simultaneous
restriction lemma; Ree form `Ree.RationalEquationField.SignedAlgebraicChartImage`).

For every level `r` and every class `x ∈ H¹(P₀, ℤ/ℓ^r)` on the proper residue
curves there is a class `y ∈ H¹(Q, ℤ/ℓ^r)` whose restriction to every generic
chart `Spec T_z` (along `suzukiAlgebraicGenericMap`) equals the restriction of
`x` along the special chart map.

The generic curve enters through `j₁ : Spec A → Q`. The statement is meant for
`j₁` the open immersion of the outer geometric affine curve into a proper
`Ω`-curve (the smooth completion, or the base-changed compactification
`outerGeometricProperOpen`); it is not true for arbitrary `j₁` (e.g. `Q` a
point). -/
def SuzukiAlgebraicChartImage (ℓ : ℕ) [Fact ℓ.Prime] {Q : Scheme.{0}}
    (j₁ : Spec (CommRingCat.of (OuterGeometricAlgebra n Ω)) ⟶ Q) : Prop :=
  ∀ (r : ℕ) (x : ellAdicFiniteHOne (outerResidueCompactification n) ℓ r),
    ∃ y : ellAdicFiniteHOne Q ℓ r,
      schemeChartRestriction (suzukiAlgebraicGenericMap n hn w extendsValue dense j₁) ℓ r y =
        schemeChartRestriction (suzukiAlgebraicSpecialMap n hn w extendsValue dense) ℓ r x

end Suzuki.ChartImage
