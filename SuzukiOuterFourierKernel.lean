/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterFourierActions
import SuzukiFixedOuterSpace
import SuzukiSummandDimension

noncomputable section
namespace Suzuki.OuterFourier
open AlgebraicGeometry CategoryTheory Ladic Polynomial
open Katz.GaussChartSpecialization
open Suzuki.FiniteCoverStalk
set_option autoImplicit false
section
variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω] [IsAlgClosed Ω] [CharP Ω 2]
variable {k : Type} [Field k] [CharP k 2] [Algebra k (OuterChartField n)]
variable {P : Scheme} (p : P ⟶ Spec (.of (OuterChartField n))) [IsProper p]
  (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) [IsOpenImmersion j]
  (hOver : j ≫ p = outerAffineStructure n)

variable [Algebra (Base n) Ω] [IsScalarTower (Base n) (OuterChartField n) Ω]
  (v : Valuation Ω NNReal)
local notation "I" => ChartInertia.preserving (B := Base n) v
local notation "πₘ" => ChartInertia.restriction (B := Base n) (M := (OuterChartField n)) v

variable [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
  (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) = originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (OuterChartField n) x.ofAbs})
  (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
local notation "E" => (fourthCoefficientField ℓ : Type)
local notation "J" => jΩ (Ω := Ω) n p j hOver
local notation "PΩ" => pΩ (Ω := Ω) n p

/-- This is the common, family-independent comparison on the explicitly
constructed gauges and compactification. -/
abbrev chartComparison :=
  OuterSpace.comparison n p j hOver v extendsValue dense hn ℓ E

set_option maxHeartbeats 240000 in
/-- For the inertia action of Katz's descended sheaf, rank and local
irreducibility are the published Airy inputs. The geometric point action
is given on the nose, and the two cohomology maps are constructed above. -/
theorem kernel_fixes
    (ρ : Representation E I (V (k := k) (Ω := Ω) n ℓ)) [ρ.IsIrreducible]
    (pointAction : ∀ g : (πₘ).ker, ρ g.val = kernelAction (k := k) n v ℓ g)
    (fourierRank : Module.finrank E (V (k := k) (Ω := Ω) n ℓ) = D n)
    (hℓ : ℓ ≠ 2) (baseChange : FiniteCoverBaseChange ℓ) (ambient : ReducedWittCompactRank ℓ E)
    (localize : OnePunctureLocalization ℓ E) (curveBetti : ArtinSchreierBetti ℓ E)
    (identities : CompactIdentity E)
    (comparison : chartComparison n p j hOver v extendsValue dense hn ℓ) :
    ∀ (g : (πₘ).ker) (x : V (k := k) (Ω := Ω) n ℓ), ρ g.val x = x := by
  exact CoverInclusion.fixed_by_dimension (DescendedFibre.family (k := k) n) ℓ (b (k := k) (Ω := Ω) n)
    n hn ρ (πₘ).ker (ChartInertia.overIntermediate v) (fun σ => (geometricFieldIso σ).hom)
    (parameterPoint_fixed (k := k) (↑(t n)⁻¹ : OuterChartField n))
    (H := CompactHOne E J) (fun σ => compactHOneAction E (outerGeometricProperPairAut n p j hOver σ))
    pointAction (FourierInclusion (k := k) (Ω := Ω) n p j hOver ℓ hℓ baseChange)
    fourierRank (OuterSpace.compactRank (Ω := Ω) n p j hOver hn ℓ E hℓ ambient)
    (fun σ => ∀ x, v (σ x) = v x) (ChartInertia.lift_preserves v)
    (OuterSpace.fixedSubspace n p j hOver v extendsValue dense hn ℓ E localize curveBetti hℓ identities comparison)

end
end Suzuki.OuterFourier
