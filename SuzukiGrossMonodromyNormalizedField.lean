/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyBaseTransport
import SuzukiGrossMonodromyMarked

/-! The field identities used to compare the two inertia actions. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Ladic
set_option autoImplicit false

local notation "kbar" => GeometricConstants
local notation "GrossBase" => LaurentSeries kbar
local notation "MarkedBase" => InertiaPoint.Base
local notation "M" => SecondExtension kbar

variable (n : ℕ) {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra GrossBase Ω]

abbrev embeddedChartField (κ : kbarˣ)
    (a : letI := scaledChartBaseAlgebra n κ Ω
      M n →ₐ[MarkedBase n] Ω) : IntermediateField GrossBase Ω :=
  IntermediateField.adjoin GrossBase
    ({a (secondS kbar n), a (secondR kbar n), a (secondZ kbar n)} : Set Ω)

theorem normalizedChartFields (hn : 1 ≤ n) {L : Type} [Field L] [Algebra GrossBase L]
    (plane : GrossPlaneCoordinates (k := kbar) (L := L) n)
    (aGross : L →ₐ[GrossBase] Ω) (v : Valuation Ω NNReal)
    [hExt : (Valued.v : Valuation GrossBase (WithZero (Multiplicative ℤ))).HasExtension v]
    (hHenselian : HenselianLocalRing (v.comap aGross.fieldRange.val.toRingHom).valuationSubring) :
    ∃ κ : kbarˣ, ∀ (a : letI := scaledChartBaseAlgebra n κ Ω
      M n →ₐ[MarkedBase n] Ω),
      HenselianLocalRing (v.comap (embeddedChartField n κ a).val.toRingHom).valuationSubring →
      (embeddedChartField n κ a).val.fieldRange = aGross.fieldRange := by
  obtain ⟨κ, hκ, compare⟩ := @gross_normalizedBranchField _ _ _ _ _ _ _ _ _ _ _
    plane aGross hn (geometricFiniteEmbedding n) _ _ v hExt hHenselian
  refine ⟨Units.mk0 κ hκ, fun a hLocal => ?_⟩
  rw [IntermediateField.fieldRange_val]
  exact compare (chartSolutionOverGross n (Units.mk0 κ hκ) Ω a) hLocal

theorem chartBorelOverGross_fixesField (κ : kbarˣ)
    (a : letI := scaledChartBaseAlgebra n κ Ω
      M n →ₐ[MarkedBase n] Ω) (v : Valuation Ω NNReal)
    (σ : ChartInertia.preserving (B := GrossBase) v) :
    chartBorelOverGross n κ Ω v a σ = 1 ↔
      ∀ x : embeddedChartField n κ a, σ.val x.val = x.val := by
  rw [chartBorelOverGross_eq_one_iff]
  have hs : (embeddedChartField n κ a : Set Ω) = Set.range a :=
    chartFieldSetOverGross n κ Ω a
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := (show x.val ∈ Set.range a from hs ▸ x.property)
    rw [← hy]
    exact h y
  · intro h x
    have hx : a x ∈ embeddedChartField n κ a := by
      change a x ∈ (embeddedChartField n κ a : Set Ω)
      rw [hs]
      exact ⟨x, rfl⟩
    exact h ⟨a x, hx⟩

end Suzuki.GrossMonodromy
