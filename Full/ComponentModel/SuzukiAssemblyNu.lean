/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiAssembly
import Full.ComponentModel.SuzukiNuScheme

/-! # Suzuki: `ν₀` at each component, and `SuzukiNormalChartImage`

* `suzukiNu0 z = Nu.nu0 …` at the leaf data of component `z` (side conditions from
  `SuzukiAssemblyLeaf.lean`), a map `quadraticGluedCurve n ⟶ closedModel z`.
* `SuzukiNu0Properties` (proved as `suzukiNu0Properties`, `SuzukiNu0Closed.lean`): the generic `Nu.nu0` is integral, universally injective, surjective.
* `SuzukiChartsReduce` (proved as `suzukiChartsReduce`, `SuzukiChartsClosed.lean`): for every `Ω` and component `z`,
  a deck automorphism and charts satisfying the generic identity (`suzukiChart_generic_affine`) and
  the reduce identity (`suzukiChart_reduce_ne`, `suzukiOwnReduce`) with
  `ν z = deck ≫ suzukiNu0 z ≫ (suzukiClosedFibreIso' z).hom`.
* `suzukiNormalChartImage_of_pieces : SuzukiNormalChartImage ℓ` from these two, the standard
  `UniversalHomeomorphismFiniteHOne` (Stacks 03SI + 04DF), `ProperHenselianFiniteHOne` (0A5G)
  and Gabber.
-/
noncomputable section
namespace Suzuki.ComponentModel.Assembly
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel Katz.FiniteCoefficients
  CategoryTheory CategoryTheory.Limits AlgebraicGeometry Suzuki.ComponentModel Suzuki.ChartImage
  Suzuki.OuterFourier
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-- The generic `ν₀` is a universal homeomorphism (integral, universally injective, surjective).
Proved as `suzukiNu0Properties` (`SuzukiNu0Closed.lean`). -/
def SuzukiNu0Properties : Prop :=
  ∀ {K : Type} [Field K] [CharP K 2] (n : ℕ) {a : K} (ha : a ≠ 0)
    (F₀ : K[X]) (hF₀ : F₀ = C a * X)
    (G : asAffineRing K 2 F₀) (hG : G = wittCoverG F₀ (quadraticSecond n (C a * X)))
    (m : ℕ) (hm : 1 ≤ m) (hFd : F₀.natDegree ≤ 2 * m) (M : ℕ) (hM : h n + 1 ≤ 2 * M)
    (G' : asInfinityRing K 2 m F₀)
    (hGc : asInfinityOverlap hFd G' =
      asInfinityOverlap hFd (asInfinityCoordinate K 2 m F₀) ^ (2 * M) * asAffineOverlap G),
    IsIntegralHom (Nu.nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) ∧
      UniversallyInjective (Nu.nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) ∧
      Surjective (Nu.nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc)

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})

local notation "mz" => suzukiChartModels n hn w extendsValue dense

/-- **`ν₀` at the component `z`**: the generic `Nu.nu0` at the leaf data of `z`. -/
def suzukiNu0 (z : (SuzukiField n)ˣ) :
    quadraticGluedCurve (K := GeometricConstants) n ⟶ closedModel n hn w extendsValue dense z :=
  Nu.nu0 n (leafConstant_ne_zero n z) (leaf₀ n z) (leaf₀_eq n z)
    (wittCoverG (leaf₀ n z) (leaf₁ n z)) rfl
    (compM₀ n hn w extendsValue z)
    (one_le_compM₀ n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
      (suzukiResidueEquiv_constants n hn w extendsValue dense))
    (leaf₀_degree n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
      (suzukiResidueEquiv_constants n hn w extendsValue dense))
    (compM₁ n hn w extendsValue z)
    (h_succ_le_compM₁ n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
      (suzukiResidueEquiv_constants n hn w extendsValue dense))
    (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z) (leaf₀ n z) (leaf₁ n z))
    (leaf_compat n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
      (suzukiResidueEquiv_constants n hn w extendsValue dense))

/-- The chart statement for one `Ω` (the generic and reduce identities), with
`ν z = deck z ≫ suzukiNu0 z ≫ (suzukiClosedFibreIso' z).hom`. -/
def SuzukiChartsReduceAt : Prop :=
  ∀ z : (SuzukiField n)ˣ,
    ∃ (deck : quadraticGluedCurve (K := GeometricConstants) n ≅
        quadraticGluedCurve (K := GeometricConstants) n)
      (chart : ∀ j : (SuzukiField n)ˣ, Spec (CommRingCat.of (chartRing n hn w extendsValue dense j)) ⟶
        suzukiComponent n hn w extendsValue z),
      (∀ j, Spec.map (CommRingCat.ofHom (mz j).generic) ≫ chart j =
        Spec.map (CommRingCat.ofHom (mz j).restrict) ≫ suzukiGenericAffine n hn w extendsValue z) ∧
      (∀ j, Spec.map (CommRingCat.ofHom (mz j).reduce) ≫ chart j =
        (algebraicResidueInclusion (outerResidueOpen n) j ≫ suzukiContraction n z ≫
          deck.hom ≫ suzukiNu0 n hn w extendsValue dense z ≫
            (suzukiClosedFibreIso' n hn w extendsValue dense z).hom) ≫
          closedFibreInclusion (suzukiComponentStructure n hn w extendsValue z))

theorem componentCharts_of_nu0 (props : SuzukiNu0Properties)
    (charts : SuzukiChartsReduceAt n hn w extendsValue dense) :
    SuzukiComponentCharts n hn w extendsValue dense := by
  haveI : ∀ z, IsIntegralHom (suzukiNu0 n hn w extendsValue dense z) := fun z => (props ..).1
  haveI : ∀ z, UniversallyInjective (suzukiNu0 n hn w extendsValue dense z) := fun z => (props ..).2.1
  haveI : ∀ z, Surjective (suzukiNu0 n hn w extendsValue dense z) := fun z => (props ..).2.2
  exact componentCharts_of_pieces n hn w extendsValue dense (suzukiNu0 n hn w extendsValue dense) charts

end Suzuki.ComponentModel.Assembly

namespace Suzuki.ComponentModel.Assembly
open Suzuki Ladic Katz.GaussChartSpecialization Katz.FiniteCoefficients AlgebraicGeometry
  CategoryTheory Suzuki.ChartImage Suzuki.OuterFourier

/-- `SuzukiChartsReduceAt` for every `Ω` of the endpoint (the binders of
`SuzukiNormalChartImage`). Proved as `suzukiChartsReduce` (`SuzukiChartsClosed.lean`). -/
def SuzukiChartsReduce : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
    (v : Valuation Ω NNReal) [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) = originalSuzukiSecondRealValuation n x)
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (OuterChartField n) x.ofAbs}),
    SuzukiChartsReduceAt n hn v extendsValue dense

/-- The valuation ring of the complete `Ω` is Henselian. -/
theorem valuationSubring_henselian {Ω : Type} [Field Ω] (v : Valuation Ω NNReal)
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))] : HenselianLocalRing v.valuationSubring := by
  haveI : CompleteSpace (CompletedAlgClosure.Base v) :=
    inferInstanceAs (CompleteSpace (WithAbs (valuationRealAbsoluteValue v)))
  exact LaurentComp.henselian_of_complete v

/-- **`SuzukiNormalChartImage` from per-component geometry.** -/
theorem suzukiNormalChartImage_of_pieces (ℓ : ℕ) [Fact ℓ.Prime]
    (invariance : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : ProperHenselianFiniteHOne ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (nu0 : SuzukiNu0Properties) (charts : SuzukiChartsReduce) :
    SuzukiNormalChartImage ℓ := by
  intro n hn _ Ω _ _ _ _ v _ _ extendsValue dense P p j hOver _ _ _ _ _
  haveI := valuationSubring_henselian v
  exact suzukiAlgebraicChartImage_of_componentCharts n hn v extendsValue dense ℓ invariance
    properBaseChange gabber
    (componentCharts_of_nu0 n hn v extendsValue dense nu0 (charts n hn v extendsValue dense)) p j hOver

end Suzuki.ComponentModel.Assembly

#print axioms Suzuki.ComponentModel.Assembly.suzukiNu0
#print axioms Suzuki.ComponentModel.Assembly.componentCharts_of_nu0
#print axioms Suzuki.ComponentModel.Assembly.suzukiNormalChartImage_of_pieces
