/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiEndpoint.Assembly
import Full.SuzukiEndpoint.Clifford
import SuzukiProjectiveStalkSource
import Full.SuzukiEndpoint.OnePointCompactification
import Full.Mathlib.IsometricExtensionUses
import Mathlib.AlgebraicGeometry.Normalization
import ReeCohomologyFinitePullbackLaws

/-! # The geometric Fourier stalk factors through the Borel quotient (chart-image route)

Copy of `Suzuki.OuterFourier.stalkFactorsOnProjectiveClosure` with the inputs
`SmoothNearbyCyclesComparison` and `IsometricAutomorphismExtension` removed. The
proper pair is the compactification of the outer Suzuki cover with one rational
point at infinity in every geometric fibre (`exists_onePointCompactification`); the outer fixed space comes from the Suzuki chart image
(`suzukiOuterFixedModKernel`) as fixed vectors modulo a kernel, consumed by
`fixed_by_dimension_modKernel` (Clifford). -/
noncomputable section
namespace Suzuki.OuterFourier
open AlgebraicGeometry CategoryTheory Ladic Polynomial
open Suzuki.FiniteCoverStalk Katz.GaussChartSpecialization Katz.FiniteCoefficients
open Suzuki.SuzukiEndpoint Suzuki.ChartImage
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- **The Suzuki chart image for one-point compactifications.** For every
complete algebraically closed valued field `Ω` of characteristic two over the
common chart field (with the valuation extending the chart valuation and the
algebraic elements dense), and every proper compactification `P` of the outer
Suzuki cover over the chart field with a single rational point at infinity in
each geometric fibre, `SuzukiAlgebraicChartImage` holds for the open immersion
`X_Ω → P_Ω`.

This is `Suzuki.ChartImage.SuzukiAlgebraicChartImage`
(`Full/SuzukiChartImage/Statement.lean`) at `j₁ = outerGeometricProperOpen`,
quantified over the data that the endpoint constructs. -/
def SuzukiOnePointChartImage (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
    (v : Valuation Ω NNReal) [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) = originalSuzukiSecondRealValuation n x)
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (OuterChartField n) x.ofAbs})
    {P : Scheme.{0}} (p : P ⟶ Spec (.of (OuterChartField n)))
    (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) (hOver : j ≫ p = outerAffineStructure n)
    [IsProper p] [IsOpenImmersion j], OuterOnePointAtInfinity n p j →
      SuzukiAlgebraicChartImage n hn v extendsValue dense ℓ (outerGeometricProperOpen n (Ω := Ω) p j hOver)

/-- **The Suzuki chart image on the smooth completion.** As
`SuzukiOnePointChartImage`, but at the relative normalization
`Q = J.normalization` of `P_Ω` in the outer geometric curve `X_Ω`
(`J = outerGeometricProperOpen`, `j₁ = J.toNormalization`). Since `X_Ω` is a
smooth affine curve and `P_Ω` is proper, `Q` is the smooth completion of
`X_Ω`; it receives a map to every proper model over the valuation ring
(valuative criterion). `suzukiNormalChartImage_of_pieces` (`Full/ComponentModel/`)
derives it from the per-leaf models and standard inputs. -/
def SuzukiNormalChartImage (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
    (v : Valuation Ω NNReal) [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) = originalSuzukiSecondRealValuation n x)
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (OuterChartField n) x.ofAbs})
    {P : Scheme.{0}} (p : P ⟶ Spec (.of (OuterChartField n)))
    (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) (hOver : j ≫ p = outerAffineStructure n)
    [IsProper p] [IsOpenImmersion j]
    [QuasiCompact (outerGeometricProperOpen n (Ω := Ω) p j hOver)]
    [QuasiSeparated (outerGeometricProperOpen n (Ω := Ω) p j hOver)],
    OuterOnePointAtInfinity n p j →
      SuzukiAlgebraicChartImage n hn v extendsValue dense ℓ
        (outerGeometricProperOpen n (Ω := Ω) p j hOver).toNormalization

/-- Standard, not formalised (S7 in `HYPOTHESES.md`, status C). Let `P` be proper over an
algebraically closed field `L`, `j : U → P` a quasi-compact open immersion
with finite complement, and `ν : Q → P` the relative normalization of `P` in
`U`. Then `ν^* : H¹(P, ℤ/ℓʳ) → H¹(Q, ℤ/ℓʳ)` is surjective.

Proof: `ν` is integral, so `ν_*` is exact on étale abelian sheaves (Stacks
Project, Lemma 59.43.5, Tag 04C2) and `H¹(Q, ℤ/ℓʳ) = H¹(P, ν_*ℤ/ℓʳ)` (Leray).
The map `ℤ/ℓʳ → ν_*ℤ/ℓʳ` is an isomorphism over `j(U)` (normalization is
local and `U → j(U)` is an isomorphism), so its kernel and cokernel are
supported on the finite set `P ∖ j(U)` of closed points with residue field
`L`; such sheaves are pushforwards along finite morphisms from `Spec L`
(Stacks, Proposition 59.55.2, Tag 03QP) and have vanishing `H^{≥1}` since
`L` is separably closed. The long exact sequences give the surjection. The
pro-étale form used here follows by Stacks, Lemma 61.19.6 (Tag 099W). -/
def ProperNormalizationFiniteHOneSurjective (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {L : Type} [Field L] [IsAlgClosed L] {P U : Scheme.{0}} (_ : P ⟶ Spec (.of L)) [IsProper ‹_›]
    (j : U ⟶ P) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j],
    (Set.range j)ᶜ.Finite → ∀ (r : ℕ) (y : ellAdicFiniteHOne j.normalization ℓ r),
      ∃ x : ellAdicFiniteHOne P ℓ r, ellAdicFiniteCohomologyPullback j.fromNormalization ℓ r 1 x = y

set_option backward.isDefEq.respectTransparency true in
set_option synthInstance.maxHeartbeats 400000 in
theorem outerGeometricProperOpen_quasiCompact (n : ℕ) {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω]
    {P : Scheme.{0}} (p : P ⟶ Spec (.of (OuterChartField n)))
    (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) (hOver : j ≫ p = outerAffineStructure n)
    [IsProper p] [IsOpenImmersion j] :
    QuasiCompact (outerGeometricProperOpen n (Ω := Ω) p j hOver) := by
  haveI : IsAffineHom (outerGeometricProperOpen n (Ω := Ω) p j hOver ≫
      outerGeometricProperStructure n (Ω := Ω) p) := isAffineHom_of_isAffine _
  exact QuasiCompact.of_comp _ (outerGeometricProperStructure n (Ω := Ω) p)

/-- The chart image on the smooth completion, with the normalization
surjectivity, gives the chart image on every one-point compactification. -/
theorem onePointChartImage_of_normal {ℓ : ℕ} [Fact ℓ.Prime] (normal : SuzukiNormalChartImage ℓ)
    (pinch : ProperNormalizationFiniteHOneSurjective ℓ) :
    SuzukiOnePointChartImage ℓ := by
  intro n hn _ Ω _ _ _ _ v _ _ extendsValue dense P p j hOver _ _ one
  haveI := outerGeometricProperOpen_quasiCompact n (Ω := Ω) p j hOver
  have hJ := normal n hn v extendsValue dense p j hOver one
  intro r x
  obtain ⟨y, hy⟩ := hJ r x
  obtain ⟨z, _, hrange⟩ := one Ω
  have fin : (Set.range (outerGeometricProperOpen n (Ω := Ω) p j hOver))ᶜ.Finite := by
    rw [outerGeometricProperOpen_range n p j hOver, ← hrange]
    exact Set.finite_range z
  obtain ⟨x', hx'⟩ := pinch (outerGeometricProperStructure n (Ω := Ω) p) _ fin r y
  refine ⟨x', ?_⟩
  rw [← hy, ← hx']
  funext i
  change ellAdicFiniteCohomologyPullback (suzukiAlgebraicGenericMap n hn v extendsValue dense _ i) ℓ r 1 x' =
    ellAdicFiniteCohomologyPullback (suzukiAlgebraicGenericMap n hn v extendsValue dense _ i) ℓ r 1
      (ellAdicFiniteCohomologyPullback (outerGeometricProperOpen n (Ω := Ω) p j hOver).fromNormalization ℓ r 1 x')
  rw [← ellAdicFiniteHOnePullback_comp]
  congr 2
  simp only [suzukiAlgebraicGenericMap, algebraicGenericMap, Category.assoc,
    Scheme.Hom.toNormalization_fromNormalization]

/-- A proper compactification of the outer Suzuki cover over the common
chart field with one rational point at infinity in every geometric fibre. -/
def OuterOnePointCompactificationExists (n : ℕ) : Prop :=
  ∃ (P : Scheme.{0}) (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P)
    (p : P ⟶ Spec (.of (OuterChartField n))) (_ : j ≫ p = outerAffineStructure n),
    IsOpenImmersion j ∧ IsProper p ∧ OuterOnePointAtInfinity n p j

/-- The outer Suzuki cover has such a compactification
(`exists_onePointCompactification`: `OuterOriginalAlgebra n` is a finite
free nonzero algebra over `M[X]`). -/
theorem outerOnePointCompactificationExists (n : ℕ) : OuterOnePointCompactificationExists n := by
  obtain ⟨P, j, p, hj, hp, hOver, one⟩ :=
    exists_onePointCompactification (K := OuterChartField n) (OuterOriginalAlgebra n)
  exact ⟨P, j, p, hOver, hj, hp, fun Ω _ _ _ => one Ω⟩

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {k Ω : Type} [Field k] [CharP k 2] [Field Ω] [IsAlgClosed Ω] [CharP Ω 2]
  [Algebra k (Base n)] [Algebra k (OuterChartField n)] [Algebra (OuterChartField n) Ω]
  [IsScalarTower k (Base n) (OuterChartField n)] [Algebra (Base n) Ω]
  [IsScalarTower (Base n) (OuterChartField n) Ω]
  (v : Valuation Ω NNReal) [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
  (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) = originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (OuterChartField n) x.ofAbs})
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] (hℓ : ℓ ≠ 2)
local notation "E" => (fourthCoefficientField ℓ : Type)

include hn extendsValue dense hℓ in
/-- Factorization of the canonical inertia representation of the
descended sheaf through the computed Borel Galois extension, without the
nearby-cycles comparison. -/
theorem stalkFactorsOnOnePointClosure
    (transport : InertiaPoint.GeometricPointTransport)
    (rank : Module.finrank E (V (k := k) (Ω := Ω) n ℓ) = D n)
    [(stalkRepresentation (k := k) n v ℓ transport).IsIrreducible]
    (cover : Katz.CoverCharacter.FiniteCoverCompactBaseChange ℓ E)
    (ambient : ReducedWittCompactRank ℓ E) (betti : ProperCurveIntegralBetti ℓ)
    (image : SuzukiOnePointChartImage ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) :
    ∃ r : Representation E (BorelGroup n) (V (k := k) (Ω := Ω) n ℓ),
      r.comp (ChartInertia.borel n v) = stalkRepresentation (k := k) n v ℓ transport := by
  obtain ⟨P, j, p, hOver, hj, hp, one⟩ := outerOnePointCompactificationExists n
  letI := hj
  letI := hp
  have compactRank := OuterSpace.compactRank (Ω := Ω) n p j hOver hn ℓ E hℓ ambient
  letI : FiniteDimensional E (CompactHOne E (jΩ (Ω := Ω) n p j hOver)) := compactRank.1
  have outer := suzukiOuterFixedModKernel n p j hOver hn v extendsValue dense ℓ hℓ torsors gabber
    finite betti (outerCompact_bijective_of_onePoint n p j hOver E one)
    (image n hn v extendsValue dense p j hOver one)
  apply ChartInertia.exists_borel_rep n v (ChartInertia.borel_surjective_free n v extendsValue dense)
  let ρ := stalkRepresentation (k := k) n v ℓ transport
  let π := ChartInertia.restriction (B := Base n) (M := OuterChartField n) v
  exact fixed_by_dimension_modKernel (DescendedFibre.family (k := k) n) ℓ (b (k := k) (Ω := Ω) n)
    n hn ρ π.ker (ChartInertia.overIntermediate v) (fun σ => (geometricFieldIso σ).hom)
    (parameterPoint_fixed (k := k) (↑(t n)⁻¹ : OuterChartField n))
    (H := CompactHOne E (jΩ (Ω := Ω) n p j hOver))
    (fun σ => compactHOneAction E (outerGeometricProperPairAut n p j hOver σ))
    (fun g => (stalkRepresentation_apply (k := k) n v ℓ transport g.val).trans (stalkAction_kernel n v ℓ g))
    (FourierInclusion (k := k) (Ω := Ω) n p j hOver ℓ hℓ (finiteCoverBaseChange ℓ cover))
    rank compactRank
    (fun σ => ∀ x, v (σ x) = v x) (ChartInertia.lift_preserves v) outer

end Suzuki.OuterFourier
