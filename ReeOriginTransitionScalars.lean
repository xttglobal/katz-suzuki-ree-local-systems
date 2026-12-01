/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCriticalGaugeTransport
import ReeOriginProductPullback

/-! Origin coordinates in the original semilinear transition. The Gaussian
integration coordinate is fixed and the quadratic root has the tame sign. -/

noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {L : Type} [Field L] [CharP L 3]
variable (v : Valuation L NNReal) (n : ℕ) (σ : L ≃+* L) (sv η : Lˣ)
variable (hv : ∀ x : L, v (σ x) = v x)
variable (hσ : σ (sv : L) = ((η * sv : Lˣ) : L)) (hη : η ^ (q n - 1) = 1)

local notation "s" => (sv : L)
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "γ" => reeGaussSignedAction v σ hv false
local notation "G" => unitGaussCompletion v

include hσ in
theorem originalOriginTransitionCoordinate :
    (γ).toRingHom.comp (originProductDiscMap v n s) =
      (originProductDiscMap v n s).comp (reeInputLineAction n σ η).toRingHom := by
  have hscale : (s^a n)⁻¹ = (η : L)^a n * σ ((s^a n)⁻¹) := by
    have he : (sv^a n)⁻¹ = η^a n * ((η*sv)^a n)⁻¹ := by
      rw [mul_pow, mul_inv_rev]
      symm
      calc
        _ = (sv^a n)⁻¹ * (η^a n * (η^a n)⁻¹) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel, mul_one]
    rw [map_inv₀, map_pow, hσ]
    exact_mod_cast congrArg (fun x : Lˣ => (x : L)) he
  let f := Polynomial.compRingHom (C (0 : L) + C ((s^a n)⁻¹) * X)
  have eq : originProductDiscMap v n s = (φ).comp f := by
    apply RingHom.ext
    intro x
    change φ (x.comp (C ((s^a n)⁻¹) * X)) =
      φ (x.comp (C 0 + C ((s^a n)⁻¹) * X))
    rw [map_zero, zero_add]
  have p := originalCriticalTransitionCoordinate n σ η false 0 0
    ((s^a n)⁻¹) ((s^a n)⁻¹) (by rw [map_zero, mul_zero]) (by
      change (s^a n)⁻¹ = (η : L)^a n * (1 * σ ((s^a n)⁻¹))
      rw [one_mul]
      exact hscale)
  apply RingHom.ext
  intro x
  rw [eq]
  change γ (φ (f x)) = φ (f (reeInputLineAction n σ η x))
  rw [reeGaussSignedAction_embedding]
  exact congrArg φ (RingHom.congr_fun p x)

private theorem originGaussianInput_fixed : γ (φ X) = φ X := by
  rw [reeGaussSignedAction_embedding]
  change φ (((X : L[X]).map σ.toRingHom)) = _
  rw [Polynomial.map_X]

include hσ hη in
theorem originalOriginTransitionError :
    γ (originProductDiscMap v n s (descentPhase n s) - φ X) =
      originProductDiscMap v n s (descentPhase n s) - φ X := by
  have base := RingHom.congr_fun (originalOriginTransitionCoordinate v n σ sv η hv hσ)
    (descentPhase n s)
  have phase : reeInputLineAction n σ η (descentPhase n s) = descentPhase n s := by
    change ((descentPhase n s).map σ.toRingHom).comp
      (C (((η^a n)⁻¹ : Lˣ) : L) * X) = _
    rw [descentPhase_map]
    have h : σ.toRingHom s = ((η * sv : Lˣ) : L) := hσ
    rw [h]
    exact localStalkCubicCovariance n sv η hη
  rw [map_sub, originGaussianInput_fixed]
  change γ (originProductDiscMap v n s (descentPhase n s)) =
    originProductDiscMap v n s (reeInputLineAction n σ η (descentPhase n s)) at base
  rw [base, phase]

include hσ hη in
theorem originalOriginTransitionGauge (g : G)
    (hg : ‖g‖ < 1) (he : g^3-g = originProductDiscMap v n s (descentPhase n s) - φ X) :
    γ g = g := by
  have hnorm : ‖γ g‖ = ‖g‖ := (AddMonoidHomClass.isometry_iff_norm γ).mp
    (reeGaussSignedAction_isometry v σ hv false) g
  apply smallCubicGauge_unique v (γ g) g (by rw [hnorm]; exact hg) hg
  rw [← map_pow, ← map_sub, he, originalOriginTransitionError v n σ sv η hv hσ hη]

include hσ hη in
/-- The exact origin multiplier is the quadratic tame character on the same
units used in the semilinear action. -/
theorem originalOriginTransitionScale :
    let d := zeroQuadraticChartXScale n s
    (η ^ ((q n - 1) / 2) : Lˣ).val * σ d =
      (η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * d := by
  change (η ^ ((q n - 1) / 2) : Lˣ).val * σ ((s^((a n-1)/2))⁻¹) =
    (η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * (s^((a n-1)/2))⁻¹
  have hu :
      η ^ ((q n - 1) / 2) * (((η * sv)^((a n - 1) / 2))⁻¹) =
        η ^ (a n * ((e n - 1) / 2)) * (sv^((a n - 1) / 2))⁻¹ := by
    rw [← localStalkOriginMultiplier n η hη, mul_pow, mul_inv_rev]
    calc
      _ = (η ^ (a n * ((e n - 1) / 2)) * (sv^((a n - 1) / 2))⁻¹) *
            (η^((a n - 1) / 2) * (η^((a n - 1) / 2))⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel, mul_one]
  rw [map_inv₀, map_pow, hσ]
  exact_mod_cast congrArg (fun x : Lˣ => (x : L)) hu

end Ree.LaurentTower
