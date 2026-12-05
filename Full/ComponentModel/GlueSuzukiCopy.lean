/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.GlueComponentModel
import Full.SuzukiChartImage.ProperModelReduction

/-! # Component models: generic glue, Suzuki namespace copy

The statements of `Full/ComponentModel/GlueComponentModel.lean` for
`Suzuki.ChartImage.ProperChartModel` (the Suzuki copy of the proper chart model,
field for field identical to the Ree one). The standard input
`Ree.ChartImage.UniversalHomeomorphismFiniteHOne` (Stacks 03SI with 04DF, 099W)
and the residue/special map lemmas are family-independent and reused as they are.
-/
noncomputable section
namespace Suzuki.ChartImage
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz.FiniteCoefficients
  Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

private theorem pullCompS {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (ℓ : ℕ) [Fact ℓ.Prime]
    (r : ℕ) (x : ellAdicFiniteHOne Z ℓ r) :
    ellAdicFiniteCohomologyPullback (f ≫ g) ℓ r 1 x =
      ellAdicFiniteCohomologyPullback f ℓ r 1 (ellAdicFiniteCohomologyPullback g ℓ r 1 x) :=
  ellAdicFiniteHOnePullback_comp f g ℓ r x

variable {I A : Type} [CommRing A] {T B D : I → Type}
  [(i : I) → CommRing (T i)] [(i : I) → CommRing (B i)] [(i : I) → CommRing (D i)]
  (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i))
  {P₀ Q : Scheme.{0}} (j₀ : Spec (CommRingCat.of (∀ i, D i)) ⟶ P₀)
  (j₁ : Spec (CommRingCat.of A) ⟶ Q)

/-- Suzuki copy of `Ree.ChartImage.componentModel_of_geometry`. -/
def componentModel_of_geometry (ℓ : ℕ) [Fact ℓ.Prime]
    (invariance : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (O : Type) [CommRing O] [HenselianLocalRing O] (𝒞 : Scheme.{0})
    (structureMap : 𝒞 ⟶ Spec (CommRingCat.of O)) [IsProper structureMap]
    (generic : Q ⟶ 𝒞) (chart : ∀ i, Spec (CommRingCat.of (B i)) ⟶ 𝒞)
    (chart_generic : ∀ i, Spec.map (CommRingCat.ofHom (m i).generic) ≫ chart i =
      Spec.map (CommRingCat.ofHom (m i).restrict) ≫ j₁ ≫ generic)
    {E : Scheme.{0}} (π : P₀ ⟶ E) (ν : E ⟶ closedFibre structureMap)
    [IsIntegralHom ν] [UniversallyInjective ν] [Surjective ν]
    (reduce_comm : ∀ i, Spec.map (CommRingCat.ofHom (m i).reduce) ≫ chart i =
      (algebraicResidueInclusion j₀ i ≫ π ≫ ν) ≫ closedFibreInclusion structureMap) :
    ProperChartModel m (j₀ ≫ π) j₁ ℓ where
  Base := O
  total := 𝒞
  structureMap := structureMap
  generic := generic
  chart := chart
  chart_generic := chart_generic
  residueChart i := algebraicResidueInclusion j₀ i ≫ π ≫ ν
  residueChart_comm := reduce_comm
  extend r x := by
    obtain ⟨u, hu⟩ := (invariance ν r).2 x
    refine ⟨u, fun i => ?_⟩
    rw [Ree.ChartImage.algebraicResidueInclusion_comp, ← Category.assoc, pullCompS, hu]

/-- Suzuki copy of `Ree.ChartImage.ComponentGeometry`. -/
structure ComponentGeometry {E : Scheme.{0}} (π : P₀ ⟶ E) : Type 1 where
  Base : Type
  [baseRing : CommRing Base]
  [baseHenselian : HenselianLocalRing Base]
  total : Scheme.{0}
  structureMap : total ⟶ Spec (CommRingCat.of Base)
  [proper : IsProper structureMap]
  generic : Q ⟶ total
  chart : ∀ i, Spec (CommRingCat.of (B i)) ⟶ total
  chart_generic : ∀ i, Spec.map (CommRingCat.ofHom (m i).generic) ≫ chart i =
    Spec.map (CommRingCat.ofHom (m i).restrict) ≫ j₁ ≫ generic
  ν : E ⟶ closedFibre structureMap
  [integral : IsIntegralHom ν]
  [universallyInjective : UniversallyInjective ν]
  [surjective : Surjective ν]
  reduce_comm : ∀ i, Spec.map (CommRingCat.ofHom (m i).reduce) ≫ chart i =
    (algebraicResidueInclusion j₀ i ≫ π ≫ ν) ≫ closedFibreInclusion structureMap

/-- The proper chart model of bundled component geometry. -/
def ComponentGeometry.toModel (ℓ : ℕ) [Fact ℓ.Prime]
    (invariance : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ) {E : Scheme.{0}}
    {π : P₀ ⟶ E} (g : ComponentGeometry m j₀ j₁ π) : ProperChartModel m (j₀ ≫ π) j₁ ℓ :=
  letI := g.baseRing
  letI := g.baseHenselian
  letI := g.proper
  letI := g.integral
  letI := g.universallyInjective
  letI := g.surjective
  componentModel_of_geometry m j₀ j₁ ℓ invariance g.Base g.total g.structureMap g.generic
    g.chart g.chart_generic π g.ν g.reduce_comm

/-- Suzuki copy of `Ree.ChartImage.chartImage_of_componentModels`. -/
theorem chartImage_of_componentModels (ℓ : ℕ) [Fact ℓ.Prime] (s : ∀ i, D i →+* B i)
    (split : ∀ i, (m i).reduce.comp (s i) = RingHom.id (D i))
    (properBaseChange : ProperHenselianFiniteHOne ℓ)
    (detect : ∀ i r, Function.Injective
      (ellAdicFiniteCohomologyPullback (Spec.map (CommRingCat.ofHom (m i).reduce)) ℓ r 1))
    {K : Type} [Fintype K] {E : K → Scheme.{0}} (π : ∀ k, P₀ ⟶ E k)
    (decompose : ∀ (r : ℕ) (x : ellAdicFiniteHOne P₀ ℓ r),
      ∃ xs : ∀ k, ellAdicFiniteHOne (E k) ℓ r,
        ∑ k, ellAdicFiniteCohomologyPullback (π k) ℓ r 1 (xs k) = x)
    (models : ∀ k, ProperChartModel m (j₀ ≫ π k) j₁ ℓ) (r : ℕ)
    (x : ellAdicFiniteHOne P₀ ℓ r) :
    ∃ y : ellAdicFiniteHOne Q ℓ r,
      schemeChartRestriction (algebraicGenericMap m j₁) ℓ r y =
        schemeChartRestriction (algebraicSpecialMap m s j₀) ℓ r x := by
  obtain ⟨xs, hxs⟩ := decompose r x
  have each := fun k => chartImage_of_properModel ℓ s split properBaseChange detect
    (models k) r (xs k)
  choose ys hys using each
  refine ⟨∑ k, ys k, ?_⟩
  rw [map_sum, ← hxs, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hys k]
  funext i
  change ellAdicFiniteCohomologyPullback (algebraicSpecialMap m s (j₀ ≫ π k) i) ℓ r 1 (xs k) =
    ellAdicFiniteCohomologyPullback (algebraicSpecialMap m s j₀ i) ℓ r 1
      (ellAdicFiniteCohomologyPullback (π k) ℓ r 1 (xs k))
  rw [Ree.ChartImage.algebraicSpecialMap_comp, pullCompS]

/-- Suzuki copy of `Ree.ChartImage.chartImage_of_coproductModels`. -/
theorem chartImage_of_coproductModels (ℓ : ℕ) [Fact ℓ.Prime] (s : ∀ i, D i →+* B i)
    (split : ∀ i, (m i).reduce.comp (s i) = RingHom.id (D i))
    (properBaseChange : ProperHenselianFiniteHOne ℓ)
    (detect : ∀ i r, Function.Injective
      (ellAdicFiniteCohomologyPullback (Spec.map (CommRingCat.ofHom (m i).reduce)) ℓ r 1))
    {K : Type} [Fintype K] [DecidableEq K] (E : K → Scheme.{0})
    (F : Type) [Field F] [IsSepClosed F]
    (str : ∀ k, E k ⟶ Spec (CommRingCat.of F)) (pt : ∀ k, Spec (CommRingCat.of F) ⟶ E k)
    (j₀ : Spec (CommRingCat.of (∀ i, D i)) ⟶ ∐ E)
    (models : ∀ k, ProperChartModel m
      (j₀ ≫ Katz.ChartModel.componentContraction E F str pt k) j₁ ℓ) (r : ℕ)
    (x : ellAdicFiniteHOne (∐ E) ℓ r) :
    ∃ y : ellAdicFiniteHOne Q ℓ r,
      schemeChartRestriction (algebraicGenericMap m j₁) ℓ r y =
        schemeChartRestriction (algebraicSpecialMap m s j₀) ℓ r x :=
  chartImage_of_componentModels m j₀ j₁ ℓ s split properBaseChange detect
    (fun k => Katz.ChartModel.componentContraction E F str pt k)
    (fun r x => ⟨fun k => ellAdicFiniteCohomologyPullback (Sigma.ι E k) ℓ r 1 x,
      Katz.ChartModel.sum_componentContraction E F str pt ℓ r x⟩) models r x

end Suzuki.ChartImage

#print axioms Suzuki.ChartImage.componentModel_of_geometry
#print axioms Suzuki.ChartImage.ComponentGeometry.toModel
#print axioms Suzuki.ChartImage.chartImage_of_componentModels
#print axioms Suzuki.ChartImage.chartImage_of_coproductModels
