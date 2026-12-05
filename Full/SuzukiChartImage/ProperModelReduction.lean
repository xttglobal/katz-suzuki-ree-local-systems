/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlgebraicChartReductionAction
import ReeCohomologyFinitePullbackLaws
import Mathlib.RingTheory.Henselian

/-! # Chart images from a proper model over a Henselian local ring

A general reduction, for an arbitrary family of chart models
`m i : ChartModelAlgebras A (T i) (B i) (D i)` with sections `s i` of the
reductions, a residue map `j₀ : Spec (∏ D i) → P₀` and a generic map
`j₁ : Spec A → Q`.

Suppose there is a proper scheme `𝒞` over a Henselian local ring, a map
`Q → 𝒞`, chart maps `Spec B i → 𝒞` compatible on generic fibres with the
charts of `Q`, whose reductions land in the closed fibre `𝒞₀`, and such that
every class on `P₀` restricted to the residue charts comes from a class on
`𝒞₀`. Then the chart restriction of every class on `P₀` (along the special
maps) is the chart restriction of a class on `Q`.

The inputs are:
* `ProperHenselianFiniteHOne` (Stacks 0A5G with the pro-étale comparison
  099W): a class on `𝒞₀` lifts to `𝒞`;
* injectivity of `H¹(Spec B i) → H¹(Spec D i)` along the reduction (in the
  application: Gabber's affine theorem, `AffineHenselianFiniteHOne`).
-/
noncomputable section
namespace Suzuki.ChartImage
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz.FiniteCoefficients
  Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The closed fibre `X ×_{Spec A} Spec κ` of a scheme over a local ring. -/
abbrev closedFibre {A : Type} [CommRing A] [IsLocalRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of A)) : Scheme.{0} :=
  pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))

/-- The inclusion of the closed fibre. -/
abbrev closedFibreInclusion {A : Type} [CommRing A] [IsLocalRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of A)) : closedFibre f ⟶ X :=
  pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))

/-- **Proper base change for H¹ over a Henselian local ring, finite constant
coefficients.**

Stacks Project, Lemma 59.85.1 (Tag 0A5G): *Let `A` be a henselian local ring.
Let `X` be a proper scheme over `A` with closed fibre `X₀`. Let `M` be a finite
abelian group. Then `H¹_ét(X, M) = H¹_ét(X₀, M)`* (the identification is the
restriction map, see its proof via finite étale covers and Lemma 58.9.1,
Tag 0A48). Here `M = ℤ/ℓ^r`.

The groups `ellAdicFiniteHOne` are pro-étale cohomology of the constant sheaf;
they agree with étale cohomology, naturally in the scheme, by Stacks
Lemma 61.19.6 (Tag 099W), applied to the constant sheaf, whose pullback
`ε⁻¹` is the constant sheaf. This is the same convention as the library's
Gabber input `AffineHenselianFiniteHOne`. -/
def ProperHenselianFiniteHOne (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {A : Type} [CommRing A] [HenselianLocalRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f] (r : ℕ),
    Function.Bijective (ellAdicFiniteCohomologyPullback (closedFibreInclusion f) ℓ r 1)

variable {I A : Type} [CommRing A] {T B D : I → Type}
  [(i : I) → CommRing (T i)] [(i : I) → CommRing (B i)] [(i : I) → CommRing (D i)]
  (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i))
  {P₀ Q : Scheme.{0}} (j₀ : Spec (CommRingCat.of (∀ i, D i)) ⟶ P₀)
  (j₁ : Spec (CommRingCat.of A) ⟶ Q)

/-- A proper model over a Henselian local ring for the chart family: the
total space `total → Spec Base` is proper, the generic curve `Q` maps to it,
each integral chart `Spec B i` maps to it compatibly with the generic charts,
the reduction `Spec D i → Spec B i → total` factors through the closed fibre,
and every finite class on `P₀`, restricted to the residue charts, is the
restriction of a class on the closed fibre. -/
structure ProperChartModel (ℓ : ℕ) [Fact ℓ.Prime] : Type 1 where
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
  residueChart : ∀ i, Spec (CommRingCat.of (D i)) ⟶ closedFibre structureMap
  residueChart_comm : ∀ i, Spec.map (CommRingCat.ofHom (m i).reduce) ≫ chart i =
    residueChart i ≫ closedFibreInclusion structureMap
  extend : ∀ (r : ℕ) (x : ellAdicFiniteHOne P₀ ℓ r),
    ∃ u : ellAdicFiniteHOne (closedFibre structureMap) ℓ r, ∀ i,
      ellAdicFiniteCohomologyPullback (residueChart i) ℓ r 1 u =
        ellAdicFiniteCohomologyPullback (algebraicResidueInclusion j₀ i) ℓ r 1 x

variable {m j₀ j₁}

/-- The chart image statement from a proper model. -/
theorem chartImage_of_properModel (ℓ : ℕ) [Fact ℓ.Prime] (s : ∀ i, D i →+* B i)
    (split : ∀ i, (m i).reduce.comp (s i) = RingHom.id (D i))
    (properBaseChange : ProperHenselianFiniteHOne ℓ)
    (detect : ∀ i r, Function.Injective
      (ellAdicFiniteCohomologyPullback (Spec.map (CommRingCat.ofHom (m i).reduce)) ℓ r 1))
    (model : ProperChartModel m j₀ j₁ ℓ) (r : ℕ) (x : ellAdicFiniteHOne P₀ ℓ r) :
    ∃ y : ellAdicFiniteHOne Q ℓ r,
      schemeChartRestriction (algebraicGenericMap m j₁) ℓ r y =
        schemeChartRestriction (algebraicSpecialMap m s j₀) ℓ r x := by
  letI := model.baseRing
  letI := model.baseHenselian
  letI := model.proper
  obtain ⟨u, hu⟩ := model.extend r x
  obtain ⟨W, hW⟩ := (properBaseChange model.structureMap r).2 u
  refine ⟨ellAdicFiniteCohomologyPullback model.generic ℓ r 1 W, ?_⟩
  funext i
  let red := Spec.map (CommRingCat.ofHom (m i).reduce)
  let sec := Spec.map (CommRingCat.ofHom (s i))
  have retract : red ≫ sec = 𝟙 _ := algebraicSection_split m s split i
  have key : ellAdicFiniteCohomologyPullback (model.chart i) ℓ r 1 W =
      ellAdicFiniteCohomologyPullback (sec ≫ red ≫ model.chart i) ℓ r 1 W := by
    apply schemeHOne_of_detecting_fibre (model.chart i) (sec ≫ red ≫ model.chart i) red _ ℓ r
      (detect i r) W
    rw [← Category.assoc red sec, retract, Category.id_comp]
  have hx : ellAdicFiniteCohomologyPullback (algebraicResidueInclusion j₀ i) ℓ r 1 x =
      ellAdicFiniteCohomologyPullback (red ≫ model.chart i) ℓ r 1 W := by
    rw [← hu i, ← hW, ← ellAdicFiniteHOnePullback_comp, model.residueChart_comm]
  change ellAdicFiniteCohomologyPullback (algebraicGenericMap m j₁ i) ℓ r 1
      (ellAdicFiniteCohomologyPullback model.generic ℓ r 1 W) =
    ellAdicFiniteCohomologyPullback (algebraicSpecialMap m s j₀ i) ℓ r 1 x
  have hg : algebraicGenericMap m j₁ i ≫ model.generic =
      Spec.map (CommRingCat.ofHom (m i).generic) ≫ model.chart i := by
    rw [model.chart_generic i, algebraicGenericMap, Category.assoc]
  have hs : algebraicSpecialMap m s j₀ i =
      Spec.map (CommRingCat.ofHom (m i).generic) ≫ sec ≫ algebraicResidueInclusion j₀ i := rfl
  rw [← ellAdicFiniteHOnePullback_comp (algebraicGenericMap m j₁ i) model.generic, hg,
    ellAdicFiniteHOnePullback_comp (Spec.map (CommRingCat.ofHom (m i).generic)) (model.chart i), key,
    hs, ellAdicFiniteHOnePullback_comp (Spec.map (CommRingCat.ofHom (m i).generic))
      (sec ≫ algebraicResidueInclusion j₀ i),
    ellAdicFiniteHOnePullback_comp sec (algebraicResidueInclusion j₀ i), hx,
    ← ellAdicFiniteHOnePullback_comp sec (red ≫ model.chart i)]

end Suzuki.ChartImage
