/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import Ree.OriginalLaurentCriticalCenterDiscs
import Ree.OriginalLaurentQuadraticChartNontrivial

/-! Separation of the original Ree critical and origin discs on one input
line. The exact centres come from the original first-coordinate field, and
their differences are compared after arbitrary valued extension. -/
noncomputable section
namespace Ree.LaurentTower

open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L : Type} [Field L] [Algebra (firstField n) L]
local notation "Labels" => ((FiniteConstants n)ˣ × FiniteConstants n)
local notation "s₀" => originalFirstClusterS n
local notation "s" => algebraMap (firstField n) L s₀

private def embeddedCriticalCentre (p : Labels) : L :=
  algebraMap (firstField n) L (originalExactCriticalCenter hn p.1 p.2)

local notation "c" => embeddedCriticalCentre (L := L) hn

variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]

private theorem embedded_pole_value : 1 < v s := by
  simpa only [map_one] using
    (Valuation.HasExtension.val_map_lt_iff (firstCoordinateValuation n) v 1 s₀).mpr
      (by simpa only [map_one] using originalFirstClusterS_value_gt_one n)

private theorem embedded_centre_value (p : Labels) : v (c p) = 1 :=
  (Valuation.HasExtension.val_map_eq_one_iff (firstCoordinateValuation n) v _).mpr
    (originalExactCriticalCenter_value hn p.1 p.2)

private theorem embedded_centre_distance (p r : Labels) (hne : p ≠ r) :
    v s⁻¹ ≤ v (c p - c r) := by
  have h := originalExactCriticalCenter_pair_distance_lower hn p r hne
  have h' : firstCoordinateValuation n (s₀⁻¹) ≤ firstCoordinateValuation n
      (originalExactCriticalCenter hn p.1 p.2 - originalExactCriticalCenter hn r.1 r.2) := by
    simpa only [map_inv₀, one_div] using h
  simpa only [map_inv₀, map_sub, embeddedCriticalCentre] using
    (Valuation.HasExtension.val_map_le_iff (firstCoordinateValuation n) v _ _).mpr h'

private theorem embedded_critical_scale_lt (p : Labels) (b : Lˣ)
    (hb : s ^ (3 * h n + 2) * (c p) ^ (m n - 2) * (b : L)^2 = -1) :
    v (b : L) < v s⁻¹ := by
  have hs := embedded_pole_value (n := n) v
  have hpositive : 0 < v s := zero_lt_one.trans hs
  have hsb := congrArg v hb
  simp only [map_mul, map_pow, embedded_centre_value hn v p, one_pow, mul_one,
    Valuation.map_neg, map_one] at hsb
  have hsq : v (b : L) ^ 2 = 1 / (v s) ^ (3 * h n + 2) := by
    rw [eq_div_iff (pow_ne_zero _ hpositive.ne'), mul_comm]
    exact hsb
  apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
  rw [hsq, map_inv₀, inv_pow, one_div]
  exact (inv_lt_inv₀ (pow_pos hpositive _) (pow_pos hpositive _)).mpr
    (pow_lt_pow_right₀ hs (by have := h_pos n; omega))

/-- The labels are the exact critical centres and one origin. -/
def originalReeDiscCentre (p : Option Labels) : L :=
  p.elim 0 c

/-- Rescaling the origin by s⁻ᵃ uses the same polynomial line. -/
def originalReeDiscScale (b : Labels → Lˣ) (p : Option Labels) : Lˣ :=
  p.elim (Units.mk0 ((s ^ a n)⁻¹)
    (inv_ne_zero (pow_ne_zero _ ((map_ne_zero (algebraMap (firstField n) L)).mpr
      (originalFirstClusterS_ne_zero n))))) b

/-- Each radius is strictly smaller than the distance to every other centre. -/
theorem originalReeDiscs_separated (b : Labels → Lˣ)
    (hb : ∀ p, s ^ (3 * h n + 2) * (c p) ^ (m n - 2) * (b p : L)^2 = -1)
    (p r : Option Labels) (hne : p ≠ r) :
    v (originalReeDiscScale b p : L) <
      v (originalReeDiscCentre hn p - originalReeDiscCentre hn r) := by
  have hs := embedded_pole_value (n := n) v
  have hi : v s⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hs
  cases p with
  | none =>
    cases r with
    | none => exact (hne rfl).elim
    | some r =>
      change v ((s ^ a n)⁻¹) < v (0 - c r)
      rw [zero_sub, Valuation.map_neg, embedded_centre_value hn v r, map_inv₀, map_pow]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hs (by unfold a; omega))
  | some p =>
    cases r with
    | none =>
      change v (b p : L) < v (c p - 0)
      rw [sub_zero, embedded_centre_value hn v p]
      exact (embedded_critical_scale_lt hn v p (b p) (hb p)).trans hi
    | some r =>
      change v (b p : L) < v (c p - c r)
      exact (embedded_critical_scale_lt hn v p (b p) (hb p)).trans_le
        (embedded_centre_distance hn v p r (fun he => hne (congrArg Option.some he)))

/-- All critical discs and the single origin disc stay disjoint over every
valuation extending the common field. -/
theorem originalReeDiscs_pairwiseDisjoint (b : Labels → Lˣ)
    (hb : ∀ p, s ^ (3 * h n + 2) * (c p) ^ (m n - 2) * (b p : L)^2 = -1)
    {E Γ : Type*} [Field E] [Algebra L E] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation E Γ) [v.HasExtension w] :
    Pairwise (fun p r : Option Labels =>
      Disjoint (disc w (originalReeDiscCentre hn p) (originalReeDiscScale b p))
        (disc w (originalReeDiscCentre hn r) (originalReeDiscScale b r))) := by
  intro p r hne
  apply disc_disjoint v w (originalReeDiscs_separated hn v b hb p r hne)
  calc
    _ < v (originalReeDiscCentre hn r - originalReeDiscCentre hn p) :=
      originalReeDiscs_separated hn v b hb r p hne.symm
    _ = _ := by
      rw [← neg_sub (originalReeDiscCentre hn p) (originalReeDiscCentre hn r), Valuation.map_neg]

/-- The exact centre descends to the first-coordinate field, but no normalized
critical scale belongs to the original splitting tower. -/
theorem originalCriticalScale_not_in_tower (p : Labels) (x : Extension n) :
    originalClusterS n ^ (3 * h n + 2) *
      (originalExactCriticalCenter hn p.1 p.2 : Extension n) ^ (m n - 2) * x^2 ≠ -1 := by
  intro hx
  let i := (firstField n).subtype (originalQuadraticChartSqrtMinusOne n)
  have hi : i ^ 2 = -1 := by
    dsimp only [i]
    rw [← map_pow, originalQuadraticChartSqrtMinusOne_square]
    let φ : firstField n →+* Extension n := (firstField n).subtype
    change φ (-(1 : firstField n)) = -(1 : Extension n)
    rw [φ.map_neg, φ.map_one]
  obtain ⟨hr, ht⟩ := quadraticChartKummer_exponents n
  let y := i * x * originalClusterS n ^ ((3 * h n + 3) / 2) *
    (originalExactCriticalCenter hn p.1 p.2 : Extension n) ^ ((m n - 1) / 2)
  exact originalPoleTimesCritical_no_square hn p.1 p.2 y
    (quadraticKummerScale_square _ _ _ _ _ _ _ _ hr ht hi hx)

end Ree.LaurentTower
