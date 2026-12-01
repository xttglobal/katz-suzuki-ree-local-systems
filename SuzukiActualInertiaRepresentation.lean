/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterFourierActions

/-! The inertia representation on the descended Fourier stalk. The
representation is constructed from functorial geometric-point transport. -/
noncomputable section
namespace Suzuki.OuterFourier
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false

section General
variable {k K Ω : Type} [Field k] [CharP k 2] [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  (v : Valuation Ω NNReal) (f : W₂ (Polynomial (Polynomial k))) (ℓ : ℕ) [Fact ℓ.Prime]
  (y : Spec (.of Ω) ⟶ Spec (.of (Polynomial k)))
  (stable : ∀ σ : Ω ≃ₐ[K] Ω, InertiaPoint.specAut σ ≫ y = y)
  (transport : InertiaPoint.GeometricPointTransport)

include transport in
private theorem containsPointRepresentation :
    ∃ ρ : Representation (fourthCoefficientField ℓ) (ChartInertia.preserving (B := K) v)
        (CoverInclusion.geomV f ℓ y), ∀ g, ρ g =
          CoverInclusion.geometricEnd f ℓ y (InertiaPoint.specAut g.val) (stable g.val) := by
  obtain ⟨r, hr⟩ := transport (K := K) y (CoverInclusion.V f ℓ) stable
  exact ⟨r.comp (ChartInertia.preserving v).subtype, fun g => hr g.val⟩

def geometricRepresentation := (containsPointRepresentation v f ℓ y stable transport).choose

theorem geometricRepresentation_apply (g : ChartInertia.preserving (B := K) v) :
    geometricRepresentation v f ℓ y stable transport g =
      CoverInclusion.geometricEnd f ℓ y (InertiaPoint.specAut g.val) (stable g.val) :=
  (containsPointRepresentation v f ℓ y stable transport).choose_spec g
end General

variable (n : ℕ) {k Ω : Type} [Field k] [CharP k 2] [Field Ω] [IsAlgClosed Ω]
  [Algebra k (Base n)] [Algebra k (OuterChartField n)] [IsScalarTower k (Base n) (OuterChartField n)]
  [Algebra (Base n) Ω] [Algebra (OuterChartField n) Ω] [IsScalarTower (Base n) (OuterChartField n) Ω]
  (v : Valuation Ω NNReal) (ℓ : ℕ) [Fact ℓ.Prime]
  (transport : InertiaPoint.GeometricPointTransport)

abbrev stalkRepresentation := geometricRepresentation v (DescendedFibre.family (k := k) n) ℓ
  (b (k := k) (Ω := Ω) n) (InertiaPoint.fixed (k := k) n) transport

theorem stalkRepresentation_apply (g : ChartInertia.preserving (B := Base n) v) :
    stalkRepresentation (k := k) n v ℓ transport g = stalkAction (k := k) n v ℓ g :=
  geometricRepresentation_apply v (DescendedFibre.family (k := k) n) ℓ (b (k := k) (Ω := Ω) n)
    (InertiaPoint.fixed (k := k) n) transport g

end Suzuki.OuterFourier
