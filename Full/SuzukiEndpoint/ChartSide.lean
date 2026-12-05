/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiChartImage.Statement
import Full.SuzukiEndpoint.ResidueDetection
import ReeChartSpecialHOne
import ReeChartHenselianHOne
import ReeAlgebraicChartAction

/-! # The Suzuki algebraic charts: injectivity and equivariance

Suzuki copies of the Ree lemmas
`Ree.RationalEquationField.signedAlgebraicSpecialMap_injective_of_torsors` and
`Ree.RationalEquationField.signedAlgebraicChartEquivariance_of_gabber`, for the
charts of `Full/SuzukiChartImage/Statement.lean`.

* The special chart restriction `H¹(P₀, ℤ/ℓʳ) → ∏_z H¹(Spec T_z, ℤ/ℓʳ)` is
  injective: the affine residue charts detect `H¹(P₀)` (`ResidueDetection.lean`)
  and each generic chart detects its reduced residue chart (torsor descent,
  `boundedChartSpecial_finiteHOne_injective`).
* Every chart-model transition acts compatibly on both chart restrictions
  (Gabber's affine analogue of proper base change for the Henselian integral
  charts, `boundedChartReduction_finiteHOne_bijective`). -/
noncomputable section
namespace Suzuki.SuzukiEndpoint
open CategoryTheory AlgebraicGeometry Ladic Polynomial
open Katz.FiniteCoefficients Katz.GaussChartSpecialization Suzuki.ChartImage
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})
  (ℓ : ℕ) [Fact ℓ.Prime]

omit [Fintype (SuzukiField n)ˣ] in
theorem outerSpecialAlgebra_isDomain (z : (SuzukiField n)ˣ) : IsDomain (OuterSpecialAlgebra n z) := by
  unfold OuterSpecialAlgebra originalSuzukiConstantQuadraticPhase
  exact quadratic_model_isDomain n _ (pow_ne_zero _ ((map_ne_zero (geometricFiniteEmbedding n)).mpr z.ne_zero))

/-- Each generic chart detects finite H¹ of its residue chart, through the
constant section of the integral chart. -/
theorem suzukiSpecialFibre_injective (torsors : FiniteHOneTorsorRepresentation ℓ)
    (z : (SuzukiField n)ˣ) (r : ℕ) :
    Function.Injective (ellAdicFiniteCohomologyPullback
      (Spec.map (CommRingCat.ofHom (suzukiChartModels n hn w extendsValue dense z).generic) ≫
        Spec.map (CommRingCat.ofHom (suzukiChartSection n hn w extendsValue dense z))) ℓ r 1) := by
  letI := outerSpecialAlgebra_isDomain n z
  exact boundedChartSpecial_finiteHOne_injective
    (outerGeometricGaussReduction n w extendsValue hn (selectedOuterChartEquiv n hn) dense)
    (outerGeometricChartEquiv n w (extendsValue := extendsValue) hn z (selectedOuterChartEquiv n hn z))
    torsors r

/-- The special chart restriction is injective on finite H¹. -/
theorem suzukiSpecialMap_injective (torsors : FiniteHOneTorsorRepresentation ℓ) (r : ℕ) :
    Function.Injective (schemeChartRestriction (suzukiAlgebraicSpecialMap n hn w extendsValue dense) ℓ r) := by
  apply schemeChartFamily_injective
    (fun z => Spec.map (CommRingCat.ofHom (suzukiChartModels n hn w extendsValue dense z).generic) ≫
        Spec.map (CommRingCat.ofHom (suzukiChartSection n hn w extendsValue dense z)))
    (algebraicResidueInclusion (outerResidueOpen n))
  · intro z
    simp only [suzukiAlgebraicSpecialMap, algebraicSpecialMap, Category.assoc]
  · exact outerResidueCharts_joint n ℓ torsors r
  · exact fun z => suzukiSpecialFibre_injective n hn w extendsValue dense ℓ torsors z r

include extendsValue in
theorem suzukiSections_split : modelSectionsSplit (suzukiChartModels n hn w extendsValue dense)
    (suzukiChartSection n hn w extendsValue dense) := fun z =>
  residueSection_splits
    (outerGeometricGaussReduction n w extendsValue hn (selectedOuterChartEquiv n hn) dense)
    (outerGeometricChartEquiv n w (extendsValue := extendsValue) hn z (selectedOuterChartEquiv n hn z))

/-- The reduction of each integral chart detects finite H¹ (Gabber). -/
theorem suzukiIntegralFibres_detect [w.IsNontrivial] (gabber : AffineHenselianFiniteHOne ℓ) :
    integralFibresDetect (suzukiChartModels n hn w extendsValue dense) ℓ := by
  obtain ⟨π, hπ, hsmall⟩ := Valuation.IsNontrivial.exists_lt_one (v := w)
  intro z r
  exact (boundedChartReduction_finiteHOne_bijective
    (outerGeometricGaussReduction n w extendsValue hn (selectedOuterChartEquiv n hn) dense)
    (outerGeometricChartEquiv n w (extendsValue := extendsValue) hn z (selectedOuterChartEquiv n hn z))
    π hπ hsmall gabber r).injective

/-- Equivariance of both chart restrictions for every chart-model transition
(Suzuki form of `signedAlgebraicChartEquivariance_of_gabber`). -/
theorem suzukiChartNaturality [w.IsNontrivial] (gabber : AffineHenselianFiniteHOne ℓ)
    {Q : Scheme.{0}} (j₁ : Spec (CommRingCat.of (OuterGeometricAlgebra n Ω)) ⟶ Q) :
    compactPairChartNaturality (suzukiChartModels n hn w extendsValue dense)
      (suzukiChartSection n hn w extendsValue dense) (outerResidueOpen n) j₁ ℓ :=
  algebraicCompactPairEquivariance _ _ (outerResidueOpen n) j₁
    (suzukiSections_split n hn w extendsValue dense) ℓ
    (suzukiIntegralFibres_detect n hn w extendsValue dense ℓ gabber)

end Suzuki.SuzukiEndpoint
