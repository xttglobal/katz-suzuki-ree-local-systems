/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeChartCusp

/-! # Gauss-level identities of a critical sheet

In the Gauss completion `G` of characteristic `3`: a unit `u` with `‖u − 1‖ < 1` and
`u² = 1 + ε X` (`v ε < 1`, `ε ≠ 0`; the Gaussian package's unit, `ε = b/c`), a sheet centre
`z ≠ 0` and radius `ρ = −z ε`. With `w = (u + 1)⁻¹` (`‖w‖ ≤ 1`, `‖w + 1‖ < 1`):

* on the own sheet (`ξ = z u`): `ρ⁻¹ (z u − z) = Zp := −X w`, `‖Zp‖ ≤ 1`, `‖Zp − X‖ < 1`;
* on the opposite sheet (`ξ = −z u`): `ρ⁻¹ (−z u − z) · τm = 1` with `τm := ε w`, `‖τm‖ < 1`.

`reduce_eq_of_close`: a bounded `x` with `‖x − p‖ < 1` (`p` a constant polynomial section)
reduces to `p`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Katz.GaussChartSpecialization
set_option autoImplicit false
set_option linter.unusedSectionVars false

section Gauss
variable {L : Type} [Field L] [CharP L 3] (v : Valuation L NNReal)

set_option hygiene false in
local notation "Gs" => unitGaussCompletion v
set_option hygiene false in
local notation "cst" x => polynomialUnitGaussEmbedding v (C x)
set_option hygiene false in
local notation "Xg" => polynomialUnitGaussEmbedding v (X : L[X])

theorem gauss_three_eq_zero : (3 : Gs) = 0 := by
  have h : (3 : L) = 0 := by exact_mod_cast CharP.cast_eq_zero L 3
  rw [show (3 : Gs) = polynomialUnitGaussEmbedding v (C (3 : L)) by rw [map_ofNat C, map_ofNat],
    h, C_0, map_zero]

theorem cst_mul_cst' (x y : L) : (cst x) * (cst y) = cst (x * y) := by
  rw [← map_mul, ← C_mul]

variable (u : Gsˣ) (hu : ‖(u : Gs) - 1‖ < 1) (ε : L) (hε : v ε < 1) (hε0 : ε ≠ 0)
  (hu2 : (u : Gs) ^ 2 = 1 + (cst ε) * Xg) (z : L) (hz : z ≠ 0)

/-- `w = (u + 1)⁻¹ = −(1 − (u − 1))⁻¹` (characteristic `3`). -/
def sheetW' : Gs := -(((Units.oneSub ((u : Gs) - 1) hu)⁻¹ : Gsˣ) : Gs)

theorem sheetW'_spec : ((u : Gs) + 1) * sheetW' v u hu = 1 := by
  have h := (Units.oneSub ((u : Gs) - 1) hu).mul_inv
  change (1 - ((u : Gs) - 1)) * _ = 1 at h
  have h3 := gauss_three_eq_zero v
  unfold sheetW'
  linear_combination h - ((((Units.oneSub ((u : Gs) - 1) hu)⁻¹ : Gsˣ) : Gs)) * h3

theorem sheetW'_norm : ‖sheetW' v u hu‖ ≤ 1 := by
  unfold sheetW'
  rw [norm_neg]
  exact gauss_oneSub_inv_norm v _ hu

theorem sheetW'_close : ‖sheetW' v u hu + 1‖ < 1 := by
  have h := (Units.oneSub ((u : Gs) - 1) hu).mul_inv
  change (1 - ((u : Gs) - 1)) * _ = 1 at h
  have e : sheetW' v u hu + 1 =
      -(((u : Gs) - 1) * (((Units.oneSub ((u : Gs) - 1) hu)⁻¹ : Gsˣ) : Gs)) := by
    unfold sheetW'
    linear_combination (-1 : Gs) * h
  rw [e, norm_neg]
  calc ‖((u : Gs) - 1) * (((Units.oneSub ((u : Gs) - 1) hu)⁻¹ : Gsˣ) : Gs)‖
      ≤ ‖(u : Gs) - 1‖ * ‖(((Units.oneSub ((u : Gs) - 1) hu)⁻¹ : Gsˣ) : Gs)‖ := norm_mul_le _ _
    _ ≤ ‖(u : Gs) - 1‖ * 1 :=
        mul_le_mul_of_nonneg_left (gauss_oneSub_inv_norm v _ hu) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hu

/-- The own-sheet coordinate `Zp = −X w`. -/
def sheetZp : Gs := -(Xg * sheetW' v u hu)

/-- The opposite-sheet cusp coordinate `τm = ε w`. -/
def sheetTau : Gs := (cst ε) * sheetW' v u hu

theorem sheetZp_norm : ‖sheetZp v u hu‖ ≤ 1 := by
  unfold sheetZp
  rw [norm_neg]
  calc ‖Xg * sheetW' v u hu‖ ≤ ‖Xg‖ * ‖sheetW' v u hu‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := by
        rw [unitGaussCoordinateNorm_X]
        exact mul_le_mul_of_nonneg_left (sheetW'_norm v u hu) zero_le_one
    _ = 1 := one_mul 1

theorem sheetZp_close : ‖sheetZp v u hu - Xg‖ < 1 := by
  have e : sheetZp v u hu - Xg = -(Xg * (sheetW' v u hu + 1)) := by unfold sheetZp; ring
  rw [e, norm_neg]
  calc ‖Xg * (sheetW' v u hu + 1)‖ ≤ ‖Xg‖ * ‖sheetW' v u hu + 1‖ := norm_mul_le _ _
    _ < 1 := by rw [unitGaussCoordinateNorm_X, one_mul]; exact sheetW'_close v u hu

include hε in
theorem sheetTau_norm : ‖sheetTau v u hu ε‖ < 1 :=
  gauss_scalar_mul_norm_lt v ε _ hε (sheetW'_norm v u hu)

include hε0 hu2 hz in
/-- Own sheet: `ρ⁻¹ (z u − z) = Zp` for `ρ = −z ε`. -/
theorem sheet_own_coordinate :
    (cst (-(z * ε))⁻¹) * ((cst z) * (u : Gs) - cst z) = sheetZp v u hu := by
  have hw := sheetW'_spec v u hu
  have hk : (cst (-(z * ε))⁻¹) * (cst z) * (cst ε) = -1 := by
    rw [cst_mul_cst', cst_mul_cst']
    have : (-(z * ε))⁻¹ * z * ε = -1 := by field_simp
    rw [this, C_neg, C_1, map_neg, map_one]
  unfold sheetZp
  -- `(u − 1) = ε X w`
  have hu1 : (u : Gs) - 1 = (cst ε) * Xg * sheetW' v u hu := by
    linear_combination (sheetW' v u hu) * hu2 - ((u : Gs) - 1) * hw
  calc (cst (-(z * ε))⁻¹) * ((cst z) * (u : Gs) - cst z)
      = (cst (-(z * ε))⁻¹) * (cst z) * ((u : Gs) - 1) := by ring
    _ = (cst (-(z * ε))⁻¹) * (cst z) * (cst ε) * (Xg * sheetW' v u hu) := by rw [hu1]; ring
    _ = -(Xg * sheetW' v u hu) := by rw [hk]; ring

include hε0 hz in
/-- Opposite sheet: `ρ⁻¹ (−z u − z) · τm = 1`. -/
theorem sheet_opposite_coordinate :
    (cst (-(z * ε))⁻¹) * (-((cst z) * (u : Gs)) - cst z) * sheetTau v u hu ε = 1 := by
  have hw := sheetW'_spec v u hu
  have hk : (cst (-(z * ε))⁻¹) * (cst z) * (cst ε) = -1 := by
    rw [cst_mul_cst', cst_mul_cst']
    have : (-(z * ε))⁻¹ * z * ε = -1 := by field_simp
    rw [this, C_neg, C_1, map_neg, map_one]
  unfold sheetTau
  calc (cst (-(z * ε))⁻¹) * (-((cst z) * (u : Gs)) - cst z) * ((cst ε) * sheetW' v u hu)
      = -((cst (-(z * ε))⁻¹) * (cst z) * (cst ε)) * (((u : Gs) + 1) * sheetW' v u hu) := by ring
    _ = 1 := by rw [hk, hw]; ring

end Gauss

section Reduce
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} (red : GaussSectionReduction v c unit)

/-- A bounded element within `< 1` of a section polynomial reduces to it. -/
theorem reduce_eq_of_close (x : integralGauss v) (p : k[X])
    (h : ‖(x : unitGaussCompletion v) - (integralGaussConstants v c unit p : unitGaussCompletion v)‖ < 1) :
    red.reduce x = p := by
  have hk : x - integralGaussConstants v c unit p ∈ RingHom.ker red.reduce := by
    rw [red.kernel]
    exact h
  rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply red.reduce, red.fixesSection,
    RingHom.id_apply, sub_eq_zero] at hk
  exact hk

theorem integralGaussConstants_X :
    (integralGaussConstants v c unit X : unitGaussCompletion v) =
      polynomialUnitGaussEmbedding v (X : L[X]) := by
  change polynomialUnitGaussEmbedding v ((X : k[X]).map c) = _
  rw [Polynomial.map_X]

end Reduce

end Katz.ComponentModel

#print axioms Katz.ComponentModel.sheet_own_coordinate
#print axioms Katz.ComponentModel.sheet_opposite_coordinate
#print axioms Katz.ComponentModel.reduce_eq_of_close
