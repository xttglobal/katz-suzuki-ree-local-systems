/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlgebraicChartReductionAction
import ReeCohomologyFinitePullbackLaws
import Mathlib.RingTheory.Henselian

/-! # Chart images from a proper model over a Henselian local ring

A family-agnostic reduction (the same design as
`Full/SuzukiChartImage/ProperModelReduction.lean`, in the namespace `Ree.ChartImage`;
the two `ProperHenselianFiniteHOne` statements are identical, and
`properHenselianFiniteHOne_ree_iff_suzuki` (`Full/Assembly/Theorem1.lean`) is `Iff.rfl`).

For chart models `m i : ChartModelAlgebras A (T i) (B i) (D i)` with sections
`s i` of the reductions, a residue map `j₀ : Spec (∏ D i) → P₀` and a generic map
`j₁ : Spec A → Q`: given a proper scheme `𝒬` over a Henselian local ring, a map
`Q → 𝒬`, chart maps `Spec B i → 𝒬` compatible with the generic charts, whose
reductions land in the closed fibre `𝒬₀`, and such that every class on `P₀`
restricted to the residue charts comes from `𝒬₀`, the chart restriction of every
class on `P₀` (along the special maps) is the chart restriction of a class on `Q`.
-/
noncomputable section
namespace Ree.ChartImage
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
abelian group. Then `H¹_ét(X, M) = H¹_ét(X₀, M)`* (the identification is
restriction to the closed fibre; its proof goes through finite étale covers and
Lemma 58.9.1, Tag 0A48). Here `M = ℤ/ℓ^r`.

`ellAdicFiniteHOne` is pro-étale cohomology of the constant sheaf; it agrees
with étale cohomology, naturally in the scheme, by Stacks Lemma 61.19.6
(Tag 099W), the pro-étale pullback `ε⁻¹` of a constant sheaf being constant.
This is the convention of the library's `AffineHenselianFiniteHOne`. -/
def ProperHenselianFiniteHOne (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {A : Type} [CommRing A] [HenselianLocalRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f] (r : ℕ),
    Function.Bijective (ellAdicFiniteCohomologyPullback (closedFibreInclusion f) ℓ r 1)

variable {I A : Type} [CommRing A] {T B D : I → Type}
  [(i : I) → CommRing (T i)] [(i : I) → CommRing (B i)] [(i : I) → CommRing (D i)]
  (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i))
  {P₀ Q : Scheme.{0}} (j₀ : Spec (CommRingCat.of (∀ i, D i)) ⟶ P₀)
  (j₁ : Spec (CommRingCat.of A) ⟶ Q)

/-- A proper model over a Henselian local ring for a chart family. -/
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

private theorem pullComp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (ℓ : ℕ) [Fact ℓ.Prime]
    (r : ℕ) (x : ellAdicFiniteHOne Z ℓ r) :
    ellAdicFiniteCohomologyPullback (f ≫ g) ℓ r 1 x =
      ellAdicFiniteCohomologyPullback f ℓ r 1 (ellAdicFiniteCohomologyPullback g ℓ r 1 x) :=
  ellAdicFiniteHOnePullback_comp f g ℓ r x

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
  let gen := Spec.map (CommRingCat.ofHom (m i).generic)
  let d := algebraicResidueInclusion j₀ i
  have retract : red ≫ sec = 𝟙 _ := algebraicSection_split m s split i
  -- the class of `W` on the closed fibre of the integral chart is `x|D_i`
  have onFibre : ellAdicFiniteCohomologyPullback red ℓ r 1
      (ellAdicFiniteCohomologyPullback (model.chart i) ℓ r 1 W) =
        ellAdicFiniteCohomologyPullback d ℓ r 1 x := by
    rw [← pullComp, model.residueChart_comm i, pullComp, hW]
    exact hu i
  -- hence, by detection on the closed fibre, it is the constant lift of `x|D_i`
  have onChart : ellAdicFiniteCohomologyPullback (model.chart i) ℓ r 1 W =
      ellAdicFiniteCohomologyPullback sec ℓ r 1 (ellAdicFiniteCohomologyPullback d ℓ r 1 x) := by
    apply detect i r
    rw [onFibre, ← pullComp, retract]
    have hid : ellAdicFiniteCohomologyPullback (𝟙 (Spec (CommRingCat.of (D i)))) ℓ r 1
        (ellAdicFiniteCohomologyPullback d ℓ r 1 x) =
        ellAdicFiniteCohomologyPullback (𝟙 _ ≫ d) ℓ r 1 x := by
      rw [pullComp]
    rw [hid, Category.id_comp]
  have hg : algebraicGenericMap m j₁ i ≫ model.generic = gen ≫ model.chart i := by
    rw [model.chart_generic i, algebraicGenericMap, Category.assoc]
  change ellAdicFiniteCohomologyPullback (algebraicGenericMap m j₁ i) ℓ r 1
      (ellAdicFiniteCohomologyPullback model.generic ℓ r 1 W) =
    ellAdicFiniteCohomologyPullback (gen ≫ sec ≫ d) ℓ r 1 x
  rw [← pullComp, hg, pullComp, onChart, pullComp, pullComp]

end Ree.ChartImage
