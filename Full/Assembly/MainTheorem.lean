/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeAssemblyHeadline
import Full.ComponentModel.ReeChartsClosed
import Full.ComponentModel.ReeSplitGeneratorProof
import Full.ComponentModel.ReeOriginAffineProved
import Full.ComponentModel.SuzukiAssemblyTheorem1
import Full.ComponentModel.SuzukiNu0Closed
import Full.ComponentModel.SuzukiChartsClosed

/-! # Theorem 1 (both families)

The two halves of Theorem 1 of the paper, with every hypothesis that is not a standard
published result removed. `HYPOTHESES.md` lists each remaining hypothesis with its source.

Compared with `Full/Assembly/Theorem1.lean`, the BLOCKED proper chart models
(`SignedProperChartModelExists`, `SuzukiNormalProperChartModel`) are gone. In their place:

* the per-component Artin–Schreier(–Witt) models of `Full/ComponentModel/` (proper over a
  Henselian valuation ring, closed fibre identified with the residue curve plus a unibranch
  cusp), proved in Lean;
* the standard `Ree.ChartImage.UniversalHomeomorphismFiniteHOne` (Stacks Prop. 59.45.4,
  Tag 03SI, with Lemma 29.46.5, Tag 04DF, read through Tag 099W), shared by both families.

The Suzuki chart input `SuzukiChartsReduce` is a theorem (`suzukiChartsReduce`).

Every chart piece of both families is proved. The last two Ree chart inputs are theorems:
`reeSplitInputs_proved` (`Full/ComponentModel/ReeSplitGeneratorProof.lean`) and
`reeOriginAffineInput_proved` (`Full/ComponentModel/ReeOriginAffineProved.lean`). Both rest on
identities about the library's own scalar-extension isomorphisms. Those isomorphisms are defined by
a cast along a phase equation, so their kernel checks are kept cheap in two ways: the computation is
done in lemmas generic in the isomorphism, and `kernel_bridge` (`Full/Mathlib/KernelBridge.lean`)
moves between statements along unapplied equalities. Neither theorem is a hypothesis of
Theorem 1. -/

noncomputable section

namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Katz Representation Module
open Katz.FiniteCoefficients Katz.GaussChartSpecialization
open Ree.LaurentTower Ree.DefiningField.PrymModel Suzuki.GrossMonodromy
open Polynomial Katz.ComponentModel
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ

/-- **Theorem 1, Ree.** -/
theorem reeMainTheorem
    (hℓ : ℓ ≠ 3) (canonical : Katz.FullLisse.CanonicalPointedRealization ℓ T)
    (homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ)
    (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ
      (Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical) fourier :=
  katzOriginalReeGeometricMonodromyOfCharts hn ℓ hℓ _
    (reeCharts_of_inputs hn _ (reeOriginAffineInput_proved hn _) (reeSplitInputs_proved hn _)).1
    (reeCharts_of_inputs hn _ (reeOriginAffineInput_proved hn _) (reeSplitInputs_proved hn _)).2
    homeomorphism
    ((properHenselianFiniteHOne_ree_iff_suzuki ℓ).mpr properBaseChange)
    torsors gabber finite Full.CurveModel.smoothProperCurveModelUniqueness hurwitz betti cover
    tame regular invariance normal fourier rigidity

end Ree.RationalEquationField

namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.WittAiry Module
open Katz.FiniteCoefficients Katz.GaussChartSpecialization
open Suzuki.SuzukiEndpoint Suzuki.OuterFourier Suzuki.ComponentModel.Assembly
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] [Fintype (SuzukiField n)ˣ]
local notation "K₀" => GeometricConstants

/-- **Theorem 1, Suzuki.** -/
theorem suzukiMainTheorem (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (canonical : Katz.FullLisse.CanonicalPointedRealization ℓ (fourthCoefficientField ℓ))
    (homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (properSupport : Katz.CoverCharacter.ProperSupportFibreTheorem (fourthCoefficientField ℓ) ℓ)
    (wittRank : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ))
    (integralBetti : ProperCurveIntegralBetti ℓ)
    (normalization : ProperNormalizationFiniteHOneSurjective ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (properFinite : ProperFiniteHOne ℓ)
    (ramification : LaurentKummerRamification)
    (exceptional : ExceptionalCharacters n (AlgebraicClosure (fourthCoefficientField ℓ)))
    (rank : WittAiryRank) (swan : WittAirySwan) (rigidity : WittAiryPhysicalRigidity)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (normal : NormalOpenFundamentalSurjectivity) (inertia : AffineBoundaryInertiaGeneration) :
    let std := Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical
    let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) :=
  suzukiTheorem1OfComponentGeometry n C K ℓ hn hℓ canonical suzukiNu0Properties suzukiChartsReduce
    homeomorphism properBaseChange properSupport wittRank integralBetti normalization torsors
    gabber properFinite ramification exceptional rank swan rigidity subgroup invariance normal
    inertia

end Suzuki.GrossMonodromy

#print axioms Ree.RationalEquationField.reeMainTheorem
#print axioms Suzuki.GrossMonodromy.suzukiMainTheorem
