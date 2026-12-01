/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeOriginPureAction
import ReeProductRingExt

/-! Compatibility of the origin chart with the original semilinear action
and its tame quadratic sign. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {L : Type} [Field L] [CharP L 3]
variable (v : Valuation L NNReal) (n : ℕ) (sv : Lˣ) (hs : 1 < v (sv : L))
local notation "s" => (sv : L)
local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "AFF" => OriginalLocalFourierProductAlgebra n s
local notation "BQ" => QuadraticKummerAlgebra (φ X)
local notation "BA" => PrimeASAlgebra 3 (φ X)
local notation "D" => reeOriginPureAlgebra v

/-- Restriction to the chosen normalized origin. -/
def originalOriginPureRestrict : AFF →+* D := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  let i : AFF →ₐ[L[X]] G ⊗[L[X]] AFF := Algebra.TensorProduct.includeRight
  exact (originalOriginProductPackage v n s sv.ne_zero hs).equiv.toRingHom.comp i.toRingHom

private theorem originalOriginPureRestrict_base (p : L[X]) :
    originalOriginPureRestrict v n sv hs (algebraMap L[X] AFF p) =
      algebraMap G D (originProductDiscMap v n s p) := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  let i : AFF →ₐ[L[X]] G ⊗[L[X]] AFF := Algebra.TensorProduct.includeRight
  let E := (originalOriginProductPackage v n s sv.ne_zero hs).equiv
  change E (i (algebraMap L[X] AFF p)) = _
  rw [i.commutes, IsScalarTower.algebraMap_apply L[X] G (G ⊗[L[X]] AFF), E.commutes]
  rfl

variable (σ : L ≃+* L) (η : Lˣ) (hv : ∀ x : L, v (σ x) = v x)
variable (hσ : σ (sv : L) = ((η * sv : Lˣ) : L)) (hη : η ^ (q n - 1) = 1)
local notation "γ" => reeGaussSignedAction v σ hv false
local notation "ξ" => (η ^ (a n * ((e n - 1) / 2)) : Lˣ)
local notation "δ" => (η ^ ((q n - 1) / 2) : Lˣ)
local notation "act" => originalGeometryProductRingAction n σ sv η hσ hη

/-- On the normalized origin, the sign is determined by the half power of
the tame multiplier. The original cubic ordinate uses the same gauge on
both sides. -/
theorem originalOriginPureAmbientSquare :
    ∃ sign : Bool, (δ : L) = (if sign then -1 else 1) ∧
      (reeOriginPureAction v σ hv sign 0).toRingHom.comp
        (originalOriginPureRestrict v n sv hs) =
      (originalOriginPureRestrict v n sv hs).comp (act).toRingHom := by
  have hodd : Odd (q n) := odd_q n
  have hN : ((q n - 1) / 2) * 2 = q n - 1 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have hδ : δ^2 = 1 := by rw [← pow_mul, hN, hη]
  have hδ' : (δ : L)^2 = (1 : L)^2 := by
    have h := congrArg (fun t : Lˣ => (t : L)) hδ
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_pow] using h
  obtain ⟨sign, hsign⟩ : ∃ sign : Bool, (δ : L) = if sign then -1 else 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hδ' with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  refine ⟨sign, hsign, ?_⟩
  let R := originalOriginPureRestrict v n sv hs
  let F := reeOriginPureAction v σ hv sign 0
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  let model := originalOriginProductPackage v n s sv.ne_zero hs
  apply originalReeProductRingHom_ext n s
  · apply RingHom.ext
    intro w
    change F (R (algebraMap L[X] AFF w)) = R (act (algebraMap L[X] AFF w))
    have hw : act (algebraMap L[X] AFF w) =
        algebraMap L[X] AFF (reeInputLineAction n σ η w) :=
      RingHom.congr_fun (reeProductSemilinearInput n σ sv η hσ hη) w
    rw [hw, originalOriginPureRestrict_base, originalOriginPureRestrict_base]
    have hc := RingHom.congr_fun (originalOriginTransitionCoordinate v n σ sv η hv hσ) w
    exact (reeOriginPureAction_base v σ hv sign 0 _).trans (congrArg (algebraMap G D) hc)
  · let X₀ := (1 : LocalQuotientCurveAlgebra n s) ⊗ₜ[L[X]] quadraticKummerGenerator (C s * X)
    let scale := zeroQuadraticChartXScale n s
    let x := quadraticKummerGenerator (φ X)
    let f := algebraMap G BQ
    have h0 : R X₀ = (1 : BA) ⊗ₜ[G] (f (φ (C scale)) * x) := model.quadratic_image
    have h1 : act X₀ = algebraMap L[X] AFF (C (ξ : L)) * X₀ :=
      originalGeometryProductRingAction_quadraticRoot n σ sv η hσ hη
    change F (R X₀) = R (act X₀)
    rw [h1, map_mul, h0, originalOriginPureRestrict_base]
    have hc : originProductDiscMap v n s (C (ξ : L)) = φ (C (ξ : L)) := by
      change φ ((C (ξ : L)).comp (C ((s ^ a n)⁻¹) * X)) = _
      rw [C_comp]
    let iQ : BQ →ₐ[G] D := Algebra.TensorProduct.includeRight
    rw [hc]
    rw [← iQ.commutes (φ (C (ξ : L)))]
    change F ((1 : BA) ⊗ₜ[G] (f (φ (C scale)) * x)) =
      ((1 : BA) ⊗ₜ[G] f (φ (C (ξ : L)))) * ((1 : BA) ⊗ₜ[G] (f (φ (C scale)) * x))
    change reeOriginPureAction v σ hv sign 0 _ = _
    rw [reeOriginPureAction_quadratic, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      reeGaussSignedAction_constant]
    have hm := originalOriginTransitionScale n σ sv η hσ hη
    change (δ : L) * σ scale = (ξ : L) * scale at hm
    cases sign
    · change (δ : L) = 1 at hsign
      rw [hsign, one_mul] at hm
      change (1 : BA) ⊗ₜ[G] (f (φ (C (σ scale))) * x) = _
      rw [hm, Polynomial.C_mul, map_mul, f.map_mul, mul_assoc]
    · change (δ : L) = -1 at hsign
      rw [hsign, neg_one_mul] at hm
      change (1 : BA) ⊗ₜ[G] (f (φ (C (σ scale))) * (-x)) = _
      rw [mul_neg, ← neg_mul, ← f.map_neg, ← (φ).map_neg, ← Polynomial.C_neg, hm,
        Polynomial.C_mul, map_mul, f.map_mul, mul_assoc]
  · let Y₀ := localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s)
    let g := model.gauge
    have h0 : R Y₀ = (primeASGenerator 3 (φ X) + algebraMap G BA g) ⊗ₜ[G] (1 : BQ) :=
      model.cubic_image
    have h1 : act Y₀ = Y₀ := originalGeometryProductRingAction_cubicRoot n σ sv η hσ hη
    change F (R Y₀) = R (act Y₀)
    rw [h1, h0]
    change reeOriginPureAction v σ hv sign 0 _ = _
    rw [reeOriginPureAction_cubic, map_zero, zero_add, originalOriginTransitionGauge v n σ sv η hv hσ hη
      g model.gauge_strict model.gauge_equation]

end Ree.LaurentTower
