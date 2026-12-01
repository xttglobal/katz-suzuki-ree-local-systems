/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SplitInvariantScalars
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic.SplitInvariant
variable {X : Scheme.{u}} {K : Type u} [Field K]
  [TopologicalSpace K] [IsTopologicalRing K]
  {G : Type*} [Group G] [Fintype G]
  {M : SheafOfModules.{u} (coefficientRing X K)} (ρ : G →* Aut M)

/-- Averaging the action on a coefficient module sheaf. -/
noncomputable def invariantAverage : M ⟶ M :=
  (∑ g : G, (ρ g).hom) ≫ coefficientScalar M ((Fintype.card G : K)⁻¹)

@[reassoc (attr := simp)]
theorem invariantAverage_fixed (h : G) : invariantAverage ρ ≫ (ρ h).hom = invariantAverage ρ := by
  unfold invariantAverage
  rw [Category.assoc, coefficientScalar_naturality (ρ h).hom, ← Category.assoc,
    Preadditive.sum_comp]
  congr 1
  calc
    ∑ g : G, (ρ g).hom ≫ (ρ h).hom = ∑ g : G, (ρ (h * g)).hom := by
      apply Finset.sum_congr rfl
      intro g _
      rw [map_mul]
      rfl
    _ = _ := Equiv.sum_comp (Equiv.mulLeft h) (fun g => (ρ g).hom)

/-- The average takes values in the fixed-section sheaf. -/
noncomputable def invariantSheafRetraction : M ⟶ invariantSheaf ρ :=
  invariantSheafLift ρ (invariantAverage ρ) (invariantAverage_fixed ρ)

@[reassoc (attr := simp)]
theorem invariantSheafRetraction_ι :
    invariantSheafRetraction ρ ≫ invariantSheafι ρ = invariantAverage ρ :=
  invariantSheafLift_ι _ _ _

variable [CharZero K]

@[reassoc (attr := simp)]
theorem invariantSheafι_average : invariantSheafι ρ ≫ invariantAverage ρ = invariantSheafι ρ := by
  have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  unfold invariantAverage
  rw [← Category.assoc, Preadditive.comp_sum]
  simp only [invariantSheafι_fixed, Finset.sum_const, Finset.card_univ]
  rw [show Fintype.card G • invariantSheafι ρ =
    invariantSheafι ρ ≫ coefficientScalar M (Fintype.card G : K) by
      rw [coefficientScalar_natCast, Preadditive.comp_nsmul, Category.comp_id]]
  rw [Category.assoc, ← coefficientScalar_mul, mul_inv_cancel₀ hc,
    coefficientScalar_one, Category.comp_id]

/-- The invariant sheaf is a retract of the original coefficient module. -/
@[reassoc (attr := simp)]
theorem invariantSheafι_retraction :
    invariantSheafι ρ ≫ invariantSheafRetraction ρ = 𝟙 (invariantSheaf ρ) := by
  apply invariantSheaf_hom_ext ρ
  simp

/-- The averaging endomorphism is idempotent. -/
@[reassoc (attr := simp)]
theorem invariantAverage_idempotent : invariantAverage ρ ≫ invariantAverage ρ = invariantAverage ρ := by
  rw [← invariantSheafRetraction_ι ρ, Category.assoc, ← Category.assoc (invariantSheafι ρ),
    invariantSheafι_retraction]
  simp
end Ladic.SplitInvariant
