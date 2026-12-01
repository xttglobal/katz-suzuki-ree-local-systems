/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.LocalSpecOpenChart
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! A coordinate whose value exceeds one cannot be regular in an open
affine chart at the closed point of the valuation spectrum. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u v

theorem valuationChart_coordinate_le_one {K : Type u} [Field K]
    {Γ : Type v} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (i : Spec R ⟶ Y) [IsOpenImmersion i]
    (f : Spec (.of v.valuationSubring) ⟶ Y) (φ : R →+* K)
    (h : Spec.map (CommRingCat.ofHom v.valuationSubring.subtype) ≫ f =
      Spec.map (CommRingCat.ofHom φ) ≫ i)
    (hx : f (IsLocalRing.closedPoint v.valuationSubring) ∈ Set.range i) (r : R) :
    v (φ r) ≤ 1 := by
  let ρ := localSpecOpenChartRingMap i f hx
  have he := localSpecOpenChartRingMap_generic i f hx
    (CommRingCat.ofHom φ) (CommRingCat.ofHom v.valuationSubring.subtype) h
  have hr : ((ρ.hom r : v.valuationSubring) : K) = φ r :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) r
  rw [← hr]
  exact (ρ.hom r).property

end Ladic
