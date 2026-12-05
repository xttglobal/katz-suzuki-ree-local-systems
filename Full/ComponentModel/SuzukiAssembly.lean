/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiAssemblyLeaf
import Full.ComponentModel.GlueSuzukiCopy
import Full.ComponentModel.OuterDomain
import Full.ComponentModel.SuzukiStructure
import Full.Mathlib.FiniteHenselian
import Full.SuzukiEndpoint.OnePointStalk
import Full.SuzukiChartImage.FromProperModel
import Full.ChartModel.ContractionExtension

/-! # Suzuki: the chart image from per-component geometry

`P₀ = outerResidueCompactification n = ∐_z quadraticGluedCurve n` over `GeometricConstants`;
the component maps are `suzukiContraction n z` (identity on component `z`, the rational point
at infinity `suzukiInfinityPt n` on every other component).

For a component `z`, over `O = w.valuationSubring` (Henselian: `LaurentComp.henselian_of_complete`):
* `𝒞_z = suzukiComponent z`, proper over `Spec O` (`asCoverStructure_proper`);
* the generic map `Q → 𝒞_z` extends `suzukiGenericAffine z` along `j₁ = J.toNormalization`
  (`outerNormalization_extend_of_isProper`, `IsDomain` from `OuterDomain.lean`);
* `ν z : quadraticGluedCurve n ⟶ (𝒞_z)₀` and the charts `Spec B_j ⟶ 𝒞_z` enter in two forms:
  - `SuzukiComponentCharts n hn w extendsValue dense` (proved: `componentCharts_of_nu0`, `SuzukiAssemblyNu.lean`): `ν z`
    integral, universally injective and surjective, and charts with the generic identity
    (`suzukiChart_generic_affine`) and the reduce identity (Q-free; Q enters only via the extension);
  - `componentCharts_of_pieces`: that Prop from a `ν₀` family on the explicit closed-fibre model
    (instances integral / universally injective / surjective) and, per component, a deck
    automorphism and charts with `ν z = deck ≫ ν₀ z ≫ (suzukiClosedFibreIso' z).hom`.

Result: `suzukiAlgebraicChartImage_of_componentCharts` (one `Ω`), from `SuzukiComponentCharts`,
the standard `UniversalHomeomorphismFiniteHOne` (Stacks 03SI + 04DF), `ProperHenselianFiniteHOne`
(0A5G) and Gabber (`AffineHenselianFiniteHOne`). For every `Ω` at once, `SuzukiNormalChartImage ℓ`
is `suzukiNormalChartImage_of_pieces` (`SuzukiAssemblyNu.lean`).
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

section Residue
variable (n : ℕ)

/-- The residue curves, one per label. -/
abbrev residueCurves : (SuzukiField n)ˣ → Scheme.{0} :=
  fun _ => quadraticGluedCurve (K := GeometricConstants) n

/-- Their structure maps. -/
abbrev residueStr : ∀ z, residueCurves n z ⟶ Spec (CommRingCat.of GeometricConstants) :=
  fun _ => quadraticGluedCurveStructureMap (K := GeometricConstants) n

/-- The rational point at infinity `(z, W) = (0, 0)` of the chart at infinity. -/
def suzukiInfinityPt : Spec (CommRingCat.of GeometricConstants) ⟶
    quadraticGluedCurve (K := GeometricConstants) n :=
  quadraticGluedInfinityChartPoint n (quadraticInfinityPoint n (0 : GeometricConstants) 0 (by simp))

/-- The contraction of `P₀` onto its component `z`. -/
abbrev suzukiContraction [Fintype (SuzukiField n)ˣ] (z : (SuzukiField n)ˣ) :
    (∐ residueCurves n) ⟶ quadraticGluedCurve (K := GeometricConstants) n := by
  classical
  exact Katz.ChartModel.componentContraction (residueCurves n) GeometricConstants (residueStr n)
    (fun _ => suzukiInfinityPt n) z

end Residue

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})

local notation "O" => w.valuationSubring
local notation "GeoA" => OuterGeometricAlgebra n Ω
/-- The bounded chart ring `B_j`. -/
abbrev chartRing (j : (SuzukiField n)ˣ) : Type :=
  boundedConstantPullback w (outerGeometricConstants n)
    (outerGeometricSmoothCharts n w extendsValue hn (selectedOuterChartEquiv n hn) dense).constantsUnit
    (OuterSpecialAlgebra n j)

local notation "mz" => suzukiChartModels n hn w extendsValue dense

/-- Proved as `componentCharts_of_nu0` (`SuzukiAssemblyNu.lean`) from `ν₀` (`SuzukiNu*.lean`)
and the charts (`SuzukiCharts*.lean`).
For every component `z`: a universal homeomorphism `ν : quadraticGluedCurve n ⟶ (𝒞_z)₀` and
charts `Spec B_j ⟶ 𝒞_z` (`suzukiChart z j`) such that the generic chart is the restriction of
the generic affine map (`suzukiChart_generic_affine`) and the reduced chart `j` is the residue
chart `j` followed by the contraction onto `z` and `ν` (the reduce identity: `suzukiChart_reduce_ne`,
`suzukiOwnReduce`). -/
def SuzukiComponentCharts : Prop :=
  ∀ z : (SuzukiField n)ˣ,
    ∃ (ν : quadraticGluedCurve (K := GeometricConstants) n ⟶
        closedFibre (suzukiComponentStructure n hn w extendsValue z))
      (chart : ∀ j : (SuzukiField n)ˣ, Spec (CommRingCat.of (chartRing n hn w extendsValue dense j)) ⟶
        suzukiComponent n hn w extendsValue z),
      IsIntegralHom ν ∧ UniversallyInjective ν ∧ Surjective ν ∧
      (∀ j, Spec.map (CommRingCat.ofHom (mz j).generic) ≫ chart j =
        Spec.map (CommRingCat.ofHom (mz j).restrict) ≫ suzukiGenericAffine n hn w extendsValue z) ∧
      (∀ j, Spec.map (CommRingCat.ofHom (mz j).reduce) ≫ chart j =
        (algebraicResidueInclusion (outerResidueOpen n) j ≫ suzukiContraction n z ≫ ν) ≫
          closedFibreInclusion (suzukiComponentStructure n hn w extendsValue z))

/-- The explicit closed-fibre model of `𝒞_z` over `GeometricConstants`, the target of `ν₀`. -/
abbrev closedModel (z : (SuzukiField n)ˣ) : Scheme.{0} :=
  asCover GeometricConstants 2 (compM₀ n hn w extendsValue z) (leaf₀ n z)
    (leaf₀_degree n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
      (suzukiResidueEquiv_constants n hn w extendsValue dense))
    (compM₁ n hn w extendsValue z)
    (wittCoverG (leaf₀ n z) (leaf₁ n z))
    (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z) (leaf₀ n z) (leaf₁ n z))
    (leaf_compat n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
      (suzukiResidueEquiv_constants n hn w extendsValue dense))

/-- **`SuzukiComponentCharts` from the pieces.** `ν₀ z` onto the explicit closed-fibre model
(integral, universally injective, surjective), and per component a deck automorphism of the leaf
and charts satisfying the generic identity (`suzukiChart_generic_affine`) and the reduce identity
for `ν z = deck ≫ ν₀ z ≫ (suzukiClosedFibreIso' z).hom`. -/
theorem componentCharts_of_pieces
    (ν₀ : ∀ z, quadraticGluedCurve (K := GeometricConstants) n ⟶
      closedModel n hn w extendsValue dense z)
    [∀ z, IsIntegralHom (ν₀ z)] [∀ z, UniversallyInjective (ν₀ z)] [∀ z, Surjective (ν₀ z)]
    (charts : ∀ z : (SuzukiField n)ˣ,
      ∃ (deck : quadraticGluedCurve (K := GeometricConstants) n ≅
          quadraticGluedCurve (K := GeometricConstants) n)
        (chart : ∀ j : (SuzukiField n)ˣ, Spec (CommRingCat.of (chartRing n hn w extendsValue dense j)) ⟶
          suzukiComponent n hn w extendsValue z),
        (∀ j, Spec.map (CommRingCat.ofHom (mz j).generic) ≫ chart j =
          Spec.map (CommRingCat.ofHom (mz j).restrict) ≫ suzukiGenericAffine n hn w extendsValue z) ∧
        (∀ j, Spec.map (CommRingCat.ofHom (mz j).reduce) ≫ chart j =
          (algebraicResidueInclusion (outerResidueOpen n) j ≫ suzukiContraction n z ≫
            deck.hom ≫ ν₀ z ≫ (suzukiClosedFibreIso' n hn w extendsValue dense z).hom) ≫
            closedFibreInclusion (suzukiComponentStructure n hn w extendsValue z))) :
    SuzukiComponentCharts n hn w extendsValue dense := by
  intro z
  obtain ⟨deck, chart, hgen, hred⟩ := charts z
  refine ⟨deck.hom ≫ ν₀ z ≫ (suzukiClosedFibreIso' n hn w extendsValue dense z).hom, chart,
    ?_, ?_, ?_, hgen, hred⟩
  · infer_instance
  · exact MorphismProperty.comp_mem @UniversallyInjective _ _ inferInstance
      (MorphismProperty.comp_mem @UniversallyInjective _ _ inferInstance inferInstance)
  · infer_instance

/-- The bridge to `outerNormalization_extend` (`ψ = O.subtype`). -/
theorem suzukiGenericAffine_structure_subtype (z : (SuzukiField n)ˣ) :
    suzukiGenericAffine n hn w extendsValue z ≫ suzukiComponentStructure n hn w extendsValue z =
      outerGeometricAffineStructure n ≫ Spec.map (CommRingCat.ofHom w.valuationSubring.subtype) := by
  rw [suzukiGenericAffine_structure, ← Spec.map_comp]
  congr 1

/-- **The Suzuki chart image at the smooth completion, for one `Ω`**, from component charts. -/
theorem suzukiAlgebraicChartImage_of_componentCharts [w.IsNontrivial] [HenselianLocalRing O]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (invariance : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : ProperHenselianFiniteHOne ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (charts : SuzukiComponentCharts n hn w extendsValue dense)
    {P : Scheme.{0}} (p : P ⟶ Spec (.of (OuterChartField n)))
    (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) (hOver : j ≫ p = outerAffineStructure n)
    [IsProper p] [IsOpenImmersion j]
    [QuasiCompact (outerGeometricProperOpen n (Ω := Ω) p j hOver)]
    [QuasiSeparated (outerGeometricProperOpen n (Ω := Ω) p j hOver)] :
    SuzukiAlgebraicChartImage n hn w extendsValue dense ℓ
      (outerGeometricProperOpen n (Ω := Ω) p j hOver).toNormalization := by
  classical
  have models : ∀ z : (SuzukiField n)ˣ, Nonempty (ProperChartModel mz
      (outerResidueOpen n ≫ suzukiContraction n z)
      (outerGeometricProperOpen n (Ω := Ω) p j hOver).toNormalization ℓ) := by
    intro z
    obtain ⟨g, hg, -⟩ := outerNormalization_extend_of_isProper n p j hOver
      w.valuationSubring.subtype (suzukiComponentStructure n hn w extendsValue z)
      (suzukiGenericAffine n hn w extendsValue z)
      (suzukiGenericAffine_structure_subtype n hn w extendsValue z)
    obtain ⟨ν, chart, hI, hU, hS, hgen, hred⟩ := charts z
    exact ⟨componentModel_of_geometry mz (outerResidueOpen n)
      (outerGeometricProperOpen n (Ω := Ω) p j hOver).toNormalization ℓ invariance O
      (suzukiComponent n hn w extendsValue z) (suzukiComponentStructure n hn w extendsValue z) g chart
      (fun i => by rw [hgen, hg]) (suzukiContraction n z) ν hred⟩
  intro r x
  obtain ⟨π, hπ0, hπ1⟩ := Valuation.IsNontrivial.exists_lt_one (v := w)
  exact chartImage_of_coproductModels mz
    (outerGeometricProperOpen n (Ω := Ω) p j hOver).toNormalization ℓ
    (suzukiChartSection n hn w extendsValue dense) (fun _ => residueSection_splits _ _)
    properBaseChange
    (fun _ r => (boundedChartReduction_finiteHOne_bijective _ _ π hπ0 hπ1 gabber r).injective)
    (residueCurves n) GeometricConstants (residueStr n) (fun _ => suzukiInfinityPt n)
    (outerResidueOpen n) (fun z => (models z).some) r x

end Suzuki.ComponentModel.Assembly

#print axioms Suzuki.ComponentModel.Assembly.componentCharts_of_pieces
#print axioms Suzuki.ComponentModel.Assembly.suzukiAlgebraicChartImage_of_componentCharts
