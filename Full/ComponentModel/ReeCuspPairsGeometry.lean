/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeCuspPairs
import ReeGeometryCharts

/-! # The valuation hypotheses of the Ree cusp pairs for the chosen charts

For the chosen chart family (`geometryCentres`, `geometryScales`):

* `reeGeometry_separated`: `v (r_i) < v (c_i − c_j)` for `i ≠ j` (the public form of the
  chart separation);
* `reeGeometry_centre_value`: `v (c_p) = 1` for a critical centre;
* `reeGeometry_scale_sq`: `v (b_p)² = 1 / v(s)^(3h+2)` and `reeGeometry_scale_lt_one`: `v b_p < 1`;
* `reeCriticalPair_hyps`: for the critical component of label `p` (centre `c_p`, scale `b_p`)
  and a chart `i ≠ some p`: `c_p − c_i ≠ 0`, `v r_i < v (c_p − c_i)`, `v b_p < v (c_p − c_i)`,
  the hypotheses of `criticalCuspPair_exists`;
* `reeOriginPair_hyps`: for the origin component and a chart `some p`: `v c_p = 1` and
  `v r_p < 1`, the hypotheses of `originCuspPair_exists`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Ree Ree.LaurentTower
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
  [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)

local notation "s" => tower (originalClusterS n)
local notation "Labels" => ((FiniteConstants n)ˣ × FiniteConstants n)
local notation "cs" => geometryCentres hn tower
local notation "rs" => geometryScales hn v constants tower ht
local notation "bs" => geometryCriticalScales hn v constants tower ht

include ht in
/-- The chart separation, public form. -/
theorem reeGeometry_separated (i j : ChartLabels n) (hne : i ≠ j) :
    v (rs i : L) < v (cs i - cs j) := by
  have eqS : s = algebraMap (firstField n) L (originalFirstClusterS n) := ht (originalFirstClusterS n)
  have hb (p : Labels) :
      (algebraMap (firstField n) L (originalFirstClusterS n)) ^ (3 * h n + 2) *
        (algebraMap (firstField n) L (originalExactCriticalCenter hn p.1 p.2)) ^ (m n - 2) *
        (bs p : L) ^ 2 = -1 := by
    rw [← eqS, ← ht]
    exact geometryCriticalScale_normalized hn v constants tower ht p
  have hcent (p : ChartLabels n) : cs p = originalReeDiscCentre hn p := by
    cases p with
    | none => rfl
    | some p => exact ht (originalExactCriticalCenter hn p.1 p.2)
  have hscale (p : ChartLabels n) : (rs p : L) = (originalReeDiscScale bs p : L) := by
    cases p with
    | some p => rfl
    | none =>
      change ((s ^ a n)⁻¹) = ((algebraMap (firstField n) L (originalFirstClusterS n) ^ a n)⁻¹)
      rw [eqS]
  rw [hcent, hcent, hscale]
  exact originalReeDiscs_separated hn v bs hb i j hne

include ht in
theorem reeGeometry_pole_value : 1 < v s :=
  geometryChart_pole_value v tower ht

include ht in
theorem reeGeometry_centre_value (p : Labels) : v (cs (some p)) = 1 := by
  change v (tower (originalExactCriticalCenter hn p.1 p.2 : Extension n)) = 1
  rw [ht]
  exact (Valuation.HasExtension.val_map_eq_one_iff (firstCoordinateValuation n) v _).mpr
    (originalExactCriticalCenter_value hn p.1 p.2)

include ht in
theorem reeGeometry_scale_sq (p : Labels) :
    v (bs p : L) ^ 2 = 1 / v s ^ (3 * h n + 2) := by
  have hs := reeGeometry_pole_value v tower ht
  have hpos : (0 : NNReal) < v s := zero_lt_one.trans hs
  have h := congrArg v (geometryCriticalScale_normalized hn v constants tower ht p)
  simp only [map_mul, map_pow, reeGeometry_centre_value hn v tower ht p, one_pow, mul_one,
    Valuation.map_neg, map_one] at h
  rw [eq_div_iff (pow_ne_zero _ hpos.ne'), mul_comm]
  exact h

include ht in
theorem reeGeometry_scale_lt_one (p : Labels) : v (bs p : L) < 1 := by
  have hs := reeGeometry_pole_value v tower ht
  have h2 : v (bs p : L) ^ 2 < 1 := by
    rw [reeGeometry_scale_sq hn v constants tower ht p]
    exact (div_lt_one (pow_pos (zero_lt_one.trans hs) _)).mpr (one_lt_pow₀ hs (by omega))
  by_contra hge
  push Not at hge
  exact absurd h2 (not_lt.mpr (one_le_pow₀ hge))

include ht in
/-- **Critical component `p` on a chart `i ≠ some p`.** -/
theorem reeCriticalPair_hyps (p : Labels) (i : ChartLabels n) (hne : i ≠ some p) :
    cs (some p) - cs i ≠ 0 ∧ v (rs i : L) < v (cs (some p) - cs i) ∧
      v (bs p : L) < v (cs (some p) - cs i) := by
  have h1 := reeGeometry_separated hn v constants tower ht i (some p) hne
  have h2 := reeGeometry_separated hn v constants tower ht (some p) i (Ne.symm hne)
  rw [Valuation.map_sub_swap] at h1
  refine ⟨?_, h1, h2⟩
  intro h0
  rw [h0, map_zero] at h2
  exact absurd h2 (not_lt.mpr zero_le)

include ht in
/-- **Origin component on a critical chart `some p`.** -/
theorem reeOriginPair_hyps (p : Labels) :
    v (cs (some p)) = 1 ∧ v (rs (some p) : L) < 1 :=
  ⟨reeGeometry_centre_value hn v tower ht p, reeGeometry_scale_lt_one hn v constants tower ht p⟩

end Katz.ComponentModel

#print axioms Katz.ComponentModel.reeCriticalPair_hyps
#print axioms Katz.ComponentModel.reeOriginPair_hyps
