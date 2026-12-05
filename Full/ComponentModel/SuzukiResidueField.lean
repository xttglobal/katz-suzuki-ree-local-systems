/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ResidueIdentifySuzuki

/-! # Suzuki: the residue field of `O_Ω` is `GeometricConstants`

For the `Ω` of the Suzuki endpoint (any valued `Ω` over `OuterChartField n` extending
`originalSuzukiSecondRealValuation n`, with algebraic elements dense), the library's
`selectedOuterGeometricResidue` gives `GeometricConstants ≃+* ResidueField O_Ω` agreeing with
the residue of the constants. Its inverse is `suzukiResidueEquiv`, and
`suzukiResidueEquiv_constants` is the retraction property `he` required by
`suzukiClosedFibreIso`; `suzukiClosedFibreIso'` is that iso with `e`, `he` supplied.
No completeness or algebraic closedness of `Ω` is needed.
-/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
  CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})

include extendsValue in
theorem suzuki_hasExtension : (originalSuzukiSecondRealValuation n).HasExtension w :=
  ⟨fun x y => by
    change originalSuzukiSecondRealValuation n x ≤ originalSuzukiSecondRealValuation n y ↔
      w (algebraMap (OuterChartField n) Ω x) ≤ w (algebraMap (OuterChartField n) Ω y)
    rw [extendsValue, extendsValue]⟩

include extendsValue dense in
theorem suzukiResidue_exists :
    ∃ e : GeometricConstants ≃+* IsLocalRing.ResidueField w.valuationSubring,
      ∀ x, ∃ hx : algebraMap (OuterChartField n) Ω (originalSuzukiSecondConstantEmbedding n x)
          ∈ w.valuationSubring,
        IsLocalRing.residue w.valuationSubring
          ⟨algebraMap (OuterChartField n) Ω (originalSuzukiSecondConstantEmbedding n x), hx⟩ = e x := by
  letI := suzuki_hasExtension n w extendsValue
  exact selectedOuterGeometricResidue n w dense

/-- **`ResidueField O_Ω ≃+* GeometricConstants`.** -/
def suzukiResidueEquiv : IsLocalRing.ResidueField w.valuationSubring ≃+* GeometricConstants :=
  (Classical.choose (suzukiResidue_exists n w extendsValue dense)).symm

/-- The residue identification is a retraction of the constants (`he`). -/
theorem suzukiResidueEquiv_constants :
    (residueMap (suzukiResidueEquiv n w extendsValue dense)).comp
      (componentConstants n hn w extendsValue) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  obtain ⟨hx, h⟩ := Classical.choose_spec (suzukiResidue_exists n w extendsValue dense) x
  change (Classical.choose (suzukiResidue_exists n w extendsValue dense)).symm
    (IsLocalRing.residue w.valuationSubring
      ⟨algebraMap (OuterChartField n) Ω (originalSuzukiSecondConstantEmbedding n x), hx⟩) = x
  rw [h, RingEquiv.symm_apply_apply]

variable (z : (SuzukiField n)ˣ)

/-- **The Suzuki closed fibre over `GeometricConstants`**, with the residue identification
supplied. -/
abbrev suzukiClosedFibreIso' :=
  suzukiClosedFibreIso n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
    (suzukiResidueEquiv_constants n hn w extendsValue dense)

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.suzukiResidueEquiv
#print axioms Suzuki.ComponentModel.suzukiResidueEquiv_constants
#print axioms Suzuki.ComponentModel.suzukiClosedFibreIso'
