/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiChartImage.Statement
import Full.SuzukiChartImage.ProperModelReduction
import ReeChartHenselianHOne

/-! # The Suzuki chart image from a proper model

`SuzukiAlgebraicChartImage` follows from two published theorems
(`ProperHenselianFiniteHOne`: Stacks 0A5G with 099W; `AffineHenselianFiniteHOne`:
Gabber, Stacks 09ZI with 099W) and one paper-specific geometric input that is
not yet formalised, `SuzukiProperChartModelExists` (BLOCKED).
-/
noncomputable section
namespace Suzuki.ChartImage
open CategoryTheory AlgebraicGeometry Ladic Katz.FiniteCoefficients Katz.GaussChartSpecialization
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

/-- **BLOCKED** (paper-specific geometry, not formalised).

There is a proper model of the generic Suzuki curve `Q` over a Henselian local
ring through which the Suzuki charts factor, whose closed fibre carries every
finite class of the proper residue curves. Precisely, a
`ProperChartModel` for the Suzuki chart models, `j₀ = outerResidueOpen n` and
the given `j₁ : Spec A → Q`:

* `Base` a Henselian local ring (intended: the valuation ring `O_Ω` of `Ω`,
  Henselian since `Ω` is complete of rank one), `total = 𝒞` proper over `Base`;
* `generic : Q → 𝒞` (intended: `Q = C` the smooth completion of the outer
  curve over `Ω`, and `C ≅ 𝒞_η`);
* `chart z : Spec B_z → 𝒞` from the bounded chart ring
  `B_z = O_Ω⟨w⟩ ⊗ D_z`, agreeing with `Spec T_z → Spec A → Q → 𝒞` on the
  generic chart, and sending the reduction `Spec D_z` into the closed fibre
  `𝒞₀` (intended: onto the affine part of the component `P_z ⊂ 𝒞₀`, the proper
  Artin–Schreier curve `v² + v = u^{h+1} + u^{2h+1}` of genus `h`);
* `extend`: every class `x ∈ H¹(P₀, ℤ/ℓ^r)` has a class on `𝒞₀` restricting to
  `x|Spec D_z` on every residue chart.

What is missing, mathematically: (a) the construction of `𝒞` (for example the
stable model over `O_Ω`; by the referee note
`psfinalization/moonshine-suzuki-uniform-monodromy/evidence/STEP2_SUZUKI_COMPARISON_REFEREE.md`
its special fibre is a star: a rational centre meeting `q` leaves once each,
namely the `q − 1` genus-`h` curves `P_z` and one curve `y² + y = t^e`),
with the chart maps `Spec B_z → 𝒞` obtained by algebraising the formal-model
maps `Spf B_z → 𝒞^` (the affinoids `U_z` have good reduction `Y_z`); and
(b) `extend`, which holds for any reduced proper curve `𝒞₀` having the `P_z`
among the normalisations of its components: `H¹(𝒞₀, Λ) → H¹(𝒞₀~, Λ)` is
surjective for the normalisation `𝒞₀~ → 𝒞₀` (the cokernel of `Λ → ν_*Λ` is
a skyscraper on the finitely many singular points, whose `H¹` vanishes), and
`H¹(𝒞₀~, Λ) = ⊕ H¹(components)`. Neither (a) nor (b) is in Mathlib or the
library. -/
def SuzukiProperChartModelExists (ℓ : ℕ) [Fact ℓ.Prime] {Q : Scheme.{0}}
    (j₁ : Spec (CommRingCat.of (OuterGeometricAlgebra n Ω)) ⟶ Q) : Prop :=
  Nonempty (ProperChartModel (suzukiChartModels n hn w extendsValue dense) (outerResidueOpen n) j₁ ℓ)

/-- **The Suzuki algebraic chart image, from a proper model.** -/
theorem suzukiAlgebraicChartImage_of_properModel [w.IsNontrivial] (ℓ : ℕ) [Fact ℓ.Prime]
    {Q : Scheme.{0}} (j₁ : Spec (CommRingCat.of (OuterGeometricAlgebra n Ω)) ⟶ Q)
    (properBaseChange : ProperHenselianFiniteHOne ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (model : SuzukiProperChartModelExists n hn w extendsValue dense ℓ j₁) :
    SuzukiAlgebraicChartImage n hn w extendsValue dense ℓ j₁ := by
  intro r x
  obtain ⟨π, hπ0, hπ1⟩ := Valuation.IsNontrivial.exists_lt_one (v := w)
  exact chartImage_of_properModel ℓ (suzukiChartSection n hn w extendsValue dense)
    (fun _ => residueSection_splits _ _) properBaseChange
    (fun _ r => (boundedChartReduction_finiteHOne_bijective _ _ π hπ0 hπ1 gabber r).injective)
    model.some r x

end Suzuki.ChartImage

#print axioms Suzuki.ChartImage.chartImage_of_properModel
#print axioms Suzuki.ChartImage.suzukiAlgebraicChartImage_of_properModel
