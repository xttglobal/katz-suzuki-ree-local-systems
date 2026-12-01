/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterFourierKernel
import SuzukiBorelQuotient
import SuzukiActualInertiaRepresentation
import GaussChartSpecializationInput

/-! The local Borel action of Katz's descended Suzuki Fourier system
at the geometric point of the marked tame quotient. -/
noncomputable section
namespace Suzuki.OuterFourier
open AlgebraicGeometry CategoryTheory Ladic Polynomial
open Suzuki.FiniteCoverStalk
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
/-- The case-specific hypotheses on the stalk are Katz's rank and local
irreducibility. Every comparison and extension is a published general
result applied to the parameter and charts constructed in this library.
The output is an equality of inertia representations. -/
theorem actualLocalBorel
    (ρ : Representation E (ChartInertia.preserving (B := Base n) v) (V (k := k) (Ω := Ω) n ℓ))
    (geometricAction : ∀ g, ρ g = stalkAction (k := k) n v ℓ g)
    (katRank : Module.finrank E (V (k := k) (Ω := Ω) n ℓ) = D n)
    [katIrreducible : ρ.IsIrreducible]
    (automorphisms : ChartInertia.IsometricAutomorphismExtension)
    (nagata : NagataCompactificationOverField)
    (baseChange : FiniteCoverBaseChange ℓ) (ambient : ReducedWittCompactRank ℓ E)
    (localize : OnePunctureLocalization ℓ E) (curveBetti : ArtinSchreierBetti ℓ E)
    (identities : CompactIdentity E)
    (nearby : Katz.GaussChartSpecialization.SmoothNearbyCyclesComparison) :
    ∃ r : Representation E (BorelGroup n) (V (k := k) (Ω := Ω) n ℓ),
      r.comp (ChartInertia.borel n v) = ρ := by
  obtain ⟨P, j, p, hj, hp, hOver⟩ := outerAffineStructure_compactification n nagata
  letI := hj
  letI := hp
  have surj := ChartInertia.borel_surjective n v extendsValue dense automorphisms
  apply ChartInertia.exists_borel_rep n v surj
  exact kernel_fixes n p j hOver v extendsValue dense hn ℓ
    ρ (fun g => (geometricAction g.val).trans (stalkAction_kernel (k := k) n v ℓ g))
    katRank hℓ baseChange ambient localize curveBetti identities (by
      letI : IsProper (outerResidueStructureMap n) := outerResidueStructureMap_proper n
      letI : Smooth (outerResidueStructureMap n) := outerResidueStructureMap_smooth n hn
      unfold chartComparison OuterSpace.comparison
      exact Katz.GaussChartSpecialization.compactChartComparison nearby _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

include hn extendsValue dense hℓ in
/-- Factorization of the canonical inertia representation of the
descended sheaf through the computed Borel Galois extension. -/
theorem stalkRepresentation_factors
    (transport : InertiaPoint.GeometricPointTransport)
    (rank : Module.finrank E (V (k := k) (Ω := Ω) n ℓ) = D n)
    [(stalkRepresentation (k := k) n v ℓ transport).IsIrreducible]
    (automorphisms : ChartInertia.IsometricAutomorphismExtension)
    (nagata : NagataCompactificationOverField)
    (baseChange : FiniteCoverBaseChange ℓ) (ambient : ReducedWittCompactRank ℓ E)
    (localize : OnePunctureLocalization ℓ E) (curveBetti : ArtinSchreierBetti ℓ E)
    (identities : CompactIdentity E)
    (nearby : Katz.GaussChartSpecialization.SmoothNearbyCyclesComparison) :
    ∃ r : Representation E (BorelGroup n) (V (k := k) (Ω := Ω) n ℓ),
      r.comp (ChartInertia.borel n v) = stalkRepresentation (k := k) n v ℓ transport :=
  actualLocalBorel n hn v extendsValue dense ℓ hℓ (stalkRepresentation (k := k) n v ℓ transport)
    (stalkRepresentation_apply (k := k) n v ℓ transport) rank automorphisms nagata baseChange ambient
    localize curveBetti identities nearby

end Suzuki.OuterFourier
