/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ReeChartImage.ProperModelReduction
import Full.ChartModel.ContractionExtension
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-! # Component models: generic glue (Ree namespace copy)

The chart image for a residue curve `P₀` that splits into components `E k`
(`P₀ = ∐ₖ E k`, or more generally whenever every class on `P₀` is a sum of
pullbacks along maps `π k : P₀ ⟶ E k`), from one proper model per component.

* (a) `UniversalHomeomorphismFiniteHOne`: topological invariance of étale
  cohomology (Stacks 03SI) for integral, universally injective, surjective
  morphisms (= universal homeomorphisms, Stacks 04DF), constant coefficients
  `ℤ/ℓ^r`, read in pro-étale cohomology through Stacks 099W.
* (b) `componentModel_of_geometry`: a proper scheme `𝒞` over a Henselian local
  ring with generic map and charts, and a morphism `ν : E ⟶ 𝒞₀` onto the closed
  fibre that is integral, universally injective and surjective, through which all
  reduced charts factor, give a `ProperChartModel m (j₀ ≫ π) j₁ ℓ`.
* (c) `chartImage_of_componentModels`: per-component models give the chart image
  for `P₀`; `chartImage_of_coproductModels` is the coproduct case, using
  `Katz.ChartModel.sum_componentContraction`.
-/
noncomputable section
namespace Ree.ChartImage
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz.FiniteCoefficients
  Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-- **Topological invariance of étale cohomology, finite constant coefficients,
degree one.**

Stacks Project, Proposition 59.45.4 (Tag 03SI), part (3): *Let `X₀ → X` be a
universal homeomorphism of schemes. Then `H^q_ét(X, F) = H^q_ét(X₀, F|X₀)` for all
`q` and any abelian sheaf `F` on `X_ét`* (the identification is pullback along
`X₀ → X`). Here `q = 1` and `F = ℤ/ℓ^r` constant, whose restriction is the
constant sheaf `ℤ/ℓ^r` on `X₀`.

The hypothesis "universal homeomorphism" is stated through Stacks Project,
Lemma 29.46.5 (Tag 04DF): *a morphism of schemes is a universal homeomorphism if
and only if it is integral, universally injective and surjective*; these are the
Mathlib classes `IsIntegralHom`, `UniversallyInjective`, `Surjective`.

`ellAdicFiniteHOne` is pro-étale cohomology of the constant sheaf; it agrees with
étale cohomology, naturally in the scheme, by Stacks Lemma 61.19.6 (Tag 099W), as
in the library's `AffineHenselianFiniteHOne` and `ProperHenselianFiniteHOne`. -/
def UniversalHomeomorphismFiniteHOne (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {X₀ X : Scheme.{0}} (ν : X₀ ⟶ X) [IsIntegralHom ν] [UniversallyInjective ν] [Surjective ν]
    (r : ℕ), Function.Bijective (ellAdicFiniteCohomologyPullback ν ℓ r 1)

private theorem pullComp' {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (ℓ : ℕ) [Fact ℓ.Prime]
    (r : ℕ) (x : ellAdicFiniteHOne Z ℓ r) :
    ellAdicFiniteCohomologyPullback (f ≫ g) ℓ r 1 x =
      ellAdicFiniteCohomologyPullback f ℓ r 1 (ellAdicFiniteCohomologyPullback g ℓ r 1 x) :=
  ellAdicFiniteHOnePullback_comp f g ℓ r x

variable {I A : Type} [CommRing A] {T B D : I → Type}
  [(i : I) → CommRing (T i)] [(i : I) → CommRing (B i)] [(i : I) → CommRing (D i)]
  (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i))
  {P₀ Q : Scheme.{0}} (j₀ : Spec (CommRingCat.of (∀ i, D i)) ⟶ P₀)
  (j₁ : Spec (CommRingCat.of A) ⟶ Q)

/-- Residue inclusions commute with a further map of the residue curve. -/
theorem algebraicResidueInclusion_comp {E : Scheme.{0}} (π : P₀ ⟶ E) (i : I) :
    algebraicResidueInclusion (j₀ ≫ π) i = algebraicResidueInclusion j₀ i ≫ π := by
  simp only [algebraicResidueInclusion, Category.assoc]

/-- Special maps commute with a further map of the residue curve. -/
theorem algebraicSpecialMap_comp (s : ∀ i, D i →+* B i) {E : Scheme.{0}} (π : P₀ ⟶ E)
    (i : I) :
    algebraicSpecialMap m s (j₀ ≫ π) i = algebraicSpecialMap m s j₀ i ≫ π := by
  simp only [algebraicSpecialMap, algebraicResidueInclusion, Category.assoc]

/-- **A component model from geometry.**

Data: a Henselian local ring `O`, a proper `𝒞 → Spec O`, a map `Q ⟶ 𝒞`, charts
`Spec B_i ⟶ 𝒞` compatible with the generic charts, a map `π : P₀ ⟶ E` (for
instance a component contraction) and `ν : E ⟶ 𝒞₀` integral, universally
injective and surjective, such that the reduction of every chart is
`Spec D_i → P₀ → E → 𝒞₀ → 𝒞`. Then `𝒞` is a proper chart model for the residue
map `j₀ ≫ π`; `extend` uses only surjectivity of `ν^*` on `H¹`, which is
`UniversalHomeomorphismFiniteHOne`. -/
def componentModel_of_geometry (ℓ : ℕ) [Fact ℓ.Prime]
    (invariance : UniversalHomeomorphismFiniteHOne ℓ)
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
    rw [algebraicResidueInclusion_comp, ← Category.assoc, pullComp', hu]

/-- The geometric input of `componentModel_of_geometry`, bundled: a proper model
`𝒞` over a Henselian local ring and a universal homeomorphism (integral,
universally injective, surjective) `ν : E ⟶ 𝒞₀` through which the reduced charts
factor via `π : P₀ ⟶ E`. -/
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
    (invariance : UniversalHomeomorphismFiniteHOne ℓ) {E : Scheme.{0}} {π : P₀ ⟶ E}
    (g : ComponentGeometry m j₀ j₁ π) : ProperChartModel m (j₀ ≫ π) j₁ ℓ :=
  letI := g.baseRing
  letI := g.baseHenselian
  letI := g.proper
  letI := g.integral
  letI := g.universallyInjective
  letI := g.surjective
  componentModel_of_geometry m j₀ j₁ ℓ invariance g.Base g.total g.structureMap g.generic
    g.chart g.chart_generic π g.ν g.reduce_comm

/-- **Chart image from component models.** Maps `π k : P₀ ⟶ E k` such
that every class on `P₀` is a sum `∑ₖ (π k)^* xₖ`, and a proper chart model for
each residue map `j₀ ≫ π k`, give the chart image for `P₀`. -/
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
  rw [algebraicSpecialMap_comp, pullComp']

/-- **Chart image from component models, coproduct case.** For `P₀ = ∐ₖ E k` over a
separably closed field `F` with points `pt k`, proper chart models for the residue maps
`j₀ ≫ componentContraction k` give the chart image for `P₀`. -/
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

end Ree.ChartImage

#print axioms Ree.ChartImage.componentModel_of_geometry
#print axioms Ree.ChartImage.chartImage_of_componentModels
#print axioms Ree.ChartImage.chartImage_of_coproductModels
