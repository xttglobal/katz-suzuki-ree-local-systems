/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiActualLocalBorel
import SuzukiAffineCompactificationSource
import SuzukiFixedIntegralBettiSource
import SuzukiFiniteCoverBaseChangeSource

/-! The geometric Fourier stalk factors through the Borel quotient
on the proper pair obtained by projective closure. -/
noncomputable section
namespace Suzuki.OuterFourier
open AlgebraicGeometry CategoryTheory Ladic Polynomial
open Suzuki.FiniteCoverStalk Katz.GaussChartSpecialization
set_option autoImplicit false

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
descended sheaf through the computed Borel Galois extension. -/
theorem stalkFactorsOnProjectiveClosure
    (transport : InertiaPoint.GeometricPointTransport)
    (rank : Module.finrank E (V (k := k) (Ω := Ω) n ℓ) = D n)
    [(stalkRepresentation (k := k) n v ℓ transport).IsIrreducible]
    (automorphisms : ChartInertia.IsometricAutomorphismExtension)
    (cover : Katz.CoverCharacter.FiniteCoverCompactBaseChange ℓ E)
    (ambient : ReducedWittCompactRank ℓ E) (betti : ProperCurveIntegralBetti ℓ)
    (nearby : Katz.GaussChartSpecialization.SmoothNearbyCyclesComparison) :
    ∃ r : Representation E (BorelGroup n) (V (k := k) (Ω := Ω) n ℓ),
      r.comp (ChartInertia.borel n v) = stalkRepresentation (k := k) n v ℓ transport := by
  obtain ⟨P, j, p, hj, hp, hOver⟩ := outerAffineProjectiveCompactification n
  letI := hj
  letI := hp
  have compare : chartComparison n p j hOver v extendsValue dense hn ℓ := by
    letI : IsProper (outerResidueStructureMap n) := outerResidueStructureMap_proper n
    letI : Smooth (outerResidueStructureMap n) := outerResidueStructureMap_smooth n hn
    unfold chartComparison OuterSpace.comparison
    exact compactChartComparison nearby _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply ChartInertia.exists_borel_rep n v (ChartInertia.borel_surjective n v extendsValue dense automorphisms)
  let ρ := stalkRepresentation (k := k) n v ℓ transport
  let π := ChartInertia.restriction (B := Base n) (M := OuterChartField n) v
  exact CoverInclusion.fixed_by_dimension (DescendedFibre.family (k := k) n) ℓ (b (k := k) (Ω := Ω) n)
    n hn ρ π.ker (ChartInertia.overIntermediate v) (fun σ => (geometricFieldIso σ).hom)
    (parameterPoint_fixed (k := k) (↑(t n)⁻¹ : OuterChartField n))
    (H := CompactHOne E (jΩ (Ω := Ω) n p j hOver))
    (fun σ => compactHOneAction E (outerGeometricProperPairAut n p j hOver σ))
    (fun g => (stalkRepresentation_apply (k := k) n v ℓ transport g.val).trans (stalkAction_kernel n v ℓ g))
    (FourierInclusion (k := k) (Ω := Ω) n p j hOver ℓ hℓ (finiteCoverBaseChange ℓ cover))
    rank (OuterSpace.compactRank (Ω := Ω) n p j hOver hn ℓ E hℓ ambient)
    (fun σ => ∀ x, v (σ x) = v x) (ChartInertia.lift_preserves v)
    (OuterSpace.fixedSubspaceFromIntegralBetti n p j hOver v extendsValue dense hn ℓ E betti compare)

end Suzuki.OuterFourier
