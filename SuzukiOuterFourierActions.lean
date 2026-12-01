/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterFourierInclusion

noncomputable section
namespace Suzuki.OuterFourier
open AlgebraicGeometry CategoryTheory Ladic Polynomial
open Katz.GaussChartSpecialization
open Suzuki.FiniteCoverStalk
set_option autoImplicit false
section
variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω] [IsAlgClosed Ω] [CharP Ω 2]
variable {k : Type} [Field k] [CharP k 2] [Algebra k (OuterChartField n)]
variable [Algebra (Base n) Ω] [IsScalarTower (Base n) (OuterChartField n) Ω]
  (v : Valuation Ω NNReal)
local notation "I" => ChartInertia.preserving (B := Base n) v
local notation "πₘ" => ChartInertia.restriction (B := Base n) (M := (OuterChartField n)) v

/-- The geometric field actions on the Fourier stalk obtained by
restriction to automorphisms fixing the chosen splitting field. -/
abbrev kernelAction (ℓ : ℕ) [Fact ℓ.Prime] (g : (πₘ).ker) :
    Module.End (fourthCoefficientField ℓ) (V (k := k) (Ω := Ω) n ℓ) :=
  let σ := ChartInertia.overIntermediate (B := Base n) (M := OuterChartField n) v g
  CoverInclusion.geometricEnd (DescendedFibre.family (k := k) n) ℓ (b (k := k) (Ω := Ω) n)
    (geometricFieldIso σ).hom (parameterPoint_fixed (k := k) (↑(t n)⁻¹ : OuterChartField n) σ)

section Canonical
variable [Algebra k (Base n)] [IsScalarTower k (Base n) (OuterChartField n)]

def stalkAction (ℓ : ℕ) [Fact ℓ.Prime] (g : ChartInertia.preserving (B := Base n) v) :
    Module.End (fourthCoefficientField ℓ) (V (k := k) (Ω := Ω) n ℓ) :=
  CoverInclusion.geometricEnd (DescendedFibre.family (k := k) n) ℓ (b (k := k) (Ω := Ω) n)
    (InertiaPoint.specAut g.val) (InertiaPoint.fixed (k := k) n g.val)

private theorem geometricEnd_congr {K : Type} [Field K] [CharP K 2]
    {Y : Scheme} (f : W₂ K[X][X]) (ℓ : ℕ) [Fact ℓ.Prime] (b : Y ⟶ Spec (.of K[X]))
    (g₁ g₂ : Y ⟶ Y) (h₁ : g₁ ≫ b = b) (h₂ : g₂ ≫ b = b) (eq : g₁ = g₂) :
    CoverInclusion.geometricEnd f ℓ b g₁ h₁ = CoverInclusion.geometricEnd f ℓ b g₂ h₂ := by
  subst g₂
  rfl

theorem stalkAction_kernel (ℓ : ℕ) [Fact ℓ.Prime]
    (g : (ChartInertia.restriction (B := Base n) (M := OuterChartField n) v).ker) :
    stalkAction (k := k) n v ℓ g.val = kernelAction (k := k) n v ℓ g :=
  geometricEnd_congr (DescendedFibre.family (k := k) n) ℓ (b (k := k) (Ω := Ω) n)
    _ _ _ _ (show InertiaPoint.specAut g.val.val = (geometricFieldIso (ChartInertia.overIntermediate v g)).hom
      from congrArg (fun u : Ω →+* Ω => Spec.map (CommRingCat.ofHom u)) (RingHom.ext (fun _ => rfl)))

end Canonical
end
end Suzuki.OuterFourier
