/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyCoordinates
import Suzuki.LaurentScaling
import SuzukiBorelQuotient

/-! The marked chart base is transported to the completed Gross quotient
by the same Laurent scaling used to compare the two local fields. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Ladic

local notation "kbar" => GeometricConstants
local notation "GrossBase" => LaurentSeries kbar
local notation "MarkedBase" => InertiaPoint.Base
local notation "ChartField" => SecondExtension kbar

/-- The scalar `κ` normalizes the pole at the Gross branch. The resulting
isomorphism sends the chart parameter to `κ τ`. -/
def chartBaseInGross (n : ℕ) (κ : kbarˣ) : MarkedBase n ≃ₐ[kbar] GrossBase :=
  (tameLaurentEquiv kbar n (geometricFiniteEmbedding n)).symm.trans (laurentScaling kbar κ⁻¹)

theorem chartBaseInGross_parameter (n : ℕ) (κ : kbarˣ) :
    chartBaseInGross n κ (tameQuotientS kbar n (geometricFiniteEmbedding n)) =
      (κ : kbar) • localS kbar := by
  change laurentScaling kbar κ⁻¹ ((tameLaurentEquiv kbar n
    (geometricFiniteEmbedding n)).symm (tameQuotientS kbar n (geometricFiniteEmbedding n))) = _
  rw [← tameLaurentEquiv_S, AlgEquiv.symm_apply_apply, laurentScaling_S, inv_inv]
  change HahnSeries.ofPowerSeries ℤ kbar (PowerSeries.C (κ : kbar)) * localS kbar = _
  rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]

variable (n : ℕ) (κ : kbarˣ) (Ω : Type) [Field Ω] [Algebra GrossBase Ω]

abbrev scaledChartBaseAlgebra : Algebra (MarkedBase n) Ω :=
  ((algebraMap GrossBase Ω).comp (chartBaseInGross n κ).toRingHom).toAlgebra

section Embedding
variable (a : letI := scaledChartBaseAlgebra n κ Ω
  ChartField n →ₐ[MarkedBase n] Ω)

theorem chartSolutionOverGross :
    CoordinateComparison.IsSolution n (algebraMap GrossBase Ω ((κ : kbar) • localS kbar))
      (a (secondS kbar n)) (a (secondR kbar n)) (a (secondZ kbar n)) := by
  letI := scaledChartBaseAlgebra n κ Ω
  have h := CoordinateComparison.secondExtension_solution kbar n (geometricFiniteEmbedding n)
  have hparam : algebraMap (MarkedBase n) Ω (tameQuotientS kbar n (geometricFiniteEmbedding n)) =
      algebraMap GrossBase Ω ((κ : kbar) • localS kbar) :=
    show algebraMap GrossBase Ω (chartBaseInGross n κ
      (tameQuotientS kbar n (geometricFiniteEmbedding n))) = _ from
      congrArg (algebraMap GrossBase Ω) (chartBaseInGross_parameter n κ)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_pow, AlgHom.commutes, hparam] using congrArg a h.1
  · simpa only [map_add, map_pow] using congrArg a h.2.1
  · simpa only [map_add, map_pow, map_mul] using congrArg a h.2.2

/-- The three coordinates generate the same embedded field also over the
Laurent presentation of the base. -/
theorem chartFieldSetOverGross :
    (IntermediateField.adjoin GrossBase
      ({a (secondS kbar n), a (secondR kbar n), a (secondZ kbar n)} : Set Ω) : Set Ω) =
      Set.range a := by
  letI := scaledChartBaseAlgebra n κ Ω
  let S : Set Ω := {a (secondS kbar n), a (secondR kbar n), a (secondZ kbar n)}
  let T := IntermediateField.adjoin GrossBase S
  let Q : IntermediateField (MarkedBase n) Ω :=
    { T.toSubfield with algebraMap_mem' := fun x => T.algebraMap_mem (chartBaseInGross n κ x) }
  have hQ : a.fieldRange ≤ Q := by
    rw [CoordinateComparison.secondExtension_fieldRange kbar n (geometricFiniteEmbedding n) a]
    change IntermediateField.adjoin (MarkedBase n) S ≤ Q
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    change x ∈ T
    exact IntermediateField.subset_adjoin GrossBase S hx
  let P : IntermediateField GrossBase Ω :=
    { a.fieldRange.toSubfield with
      algebraMap_mem' := fun x => by
        refine ⟨algebraMap (MarkedBase n) (ChartField n) ((chartBaseInGross n κ).symm x), ?_⟩
        change a (algebraMap (MarkedBase n) (ChartField n) ((chartBaseInGross n κ).symm x)) = _
        rw [a.commutes]
        change algebraMap GrossBase Ω ((chartBaseInGross n κ) ((chartBaseInGross n κ).symm x)) = _
        rw [AlgEquiv.apply_symm_apply] }
  have hP : T ≤ P := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (rfl | rfl | hg)
    · exact ⟨secondS kbar n, rfl⟩
    · exact ⟨secondR kbar n, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact ⟨secondZ kbar n, rfl⟩
  apply Set.Subset.antisymm
  · intro x hx
    exact hP (show x ∈ T from hx)
  · intro x hx
    exact (show x ∈ T from hQ (show x ∈ a.fieldRange from hx))

/-- Transport the chosen comparison inertia action across the base
presentation. It is the same ring automorphism of the geometric field. -/
def overChartBase (σ : Ω ≃ₐ[GrossBase] Ω) :
    letI := scaledChartBaseAlgebra n κ Ω
    Ω ≃ₐ[MarkedBase n] Ω := by
  letI := scaledChartBaseAlgebra n κ Ω
  exact { σ.toRingEquiv with commutes' := fun x => σ.commutes (chartBaseInGross n κ x) }

end Embedding

/-- The same geometric field automorphism is viewed over the scaled chart
field. The valued subgroup is unchanged by this presentation. -/
def chartInertiaAcrossBase (v : Valuation Ω NNReal) :
    letI := scaledChartBaseAlgebra n κ Ω
    Suzuki.ChartInertia.preserving (B := GrossBase) v →*
      Suzuki.ChartInertia.preserving (B := MarkedBase n) v := by
  letI := scaledChartBaseAlgebra n κ Ω
  refine MonoidHom.mk' (fun σ => ⟨overChartBase n κ Ω σ.val, σ.property⟩)
    (fun x y => ?_)
  apply Subtype.ext
  apply AlgEquiv.ext
  intro z
  rfl

/-- The chart-side finite quotient after reading the base in the Gross
Laurent parameter. -/
def chartBorelOverGross (v : Valuation Ω NNReal)
    (a : letI := scaledChartBaseAlgebra n κ Ω
      ChartField n →ₐ[MarkedBase n] Ω) :
    Suzuki.ChartInertia.preserving (B := GrossBase) v →* BorelGroup n := by
  letI aBase := scaledChartBaseAlgebra n κ Ω
  letI aChart : Algebra (ChartField n) Ω := a.toRingHom.toAlgebra
  let aTower : Algebra (MarkedBase n) (ChartField n) := inferInstance
  letI : SMul (MarkedBase n) Ω := aBase.toSMul
  letI : SMul (ChartField n) Ω := aChart.toSMul
  letI : SMul (MarkedBase n) (ChartField n) := aTower.toSMul
  letI : @IsScalarTower (MarkedBase n) (ChartField n) Ω aTower.toSMul aChart.toSMul aBase.toSMul :=
    IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  exact (Suzuki.ChartInertia.borel n v).comp (chartInertiaAcrossBase n κ Ω v)

theorem chartBorelOverGross_eq_one_iff (v : Valuation Ω NNReal)
    (a : letI := scaledChartBaseAlgebra n κ Ω
      ChartField n →ₐ[MarkedBase n] Ω)
    (σ : Suzuki.ChartInertia.preserving (B := GrossBase) v) :
    chartBorelOverGross n κ Ω v a σ = 1 ↔ ∀ x, σ.val (a x) = a x := by
  letI aBase := scaledChartBaseAlgebra n κ Ω
  letI aChart : Algebra (ChartField n) Ω := a.toRingHom.toAlgebra
  let aTower : Algebra (MarkedBase n) (ChartField n) := inferInstance
  letI : SMul (MarkedBase n) Ω := aBase.toSMul
  letI : SMul (ChartField n) Ω := aChart.toSMul
  letI : SMul (MarkedBase n) (ChartField n) := aTower.toSMul
  letI : @IsScalarTower (MarkedBase n) (ChartField n) Ω aTower.toSMul aChart.toSMul aBase.toSMul :=
    IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  exact Suzuki.ChartInertia.borel_eq_one_iff n v (chartInertiaAcrossBase n κ Ω v σ)

end Suzuki.GrossMonodromy
