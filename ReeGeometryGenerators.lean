/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometryInertia

/-! The integration, quadratic-root and Artin–Schreier coordinates under
the semilinear action on the product cover. -/

noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {L : Type} [Field L] [CharP L 3]
variable (n : ℕ) (σ : L ≃+* L) (s η : Lˣ)
variable (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1)

local notation "s₀" => (s : L)
local notation "A" => OriginalLocalFourierProductAlgebra n s₀
local notation "B" => QuadraticLocalCurveAlgebra n s₀
local notation "act" => originalGeometryProductRingAction n σ s η hσ hη
local notation "actB" => originalGeometryQuadraticRingAction n σ s η hσ hη
local notation "ξ" => η ^ (a n * ((e n - 1) / 2))
local notation "ω" => ((η ^ a n)⁻¹ : Lˣ)
local notation "ι" => (algebraMap L[X] A)
local notation "ιB" => (algebraMap L[X] B)

private theorem originalGeometryProductEquiv_constant (x : L) :
    letI := quadraticCurveQuotientAlgebra n s₀
    originalLocalFourierProductCurveEquiv n s₀ s.ne_zero (ι (C x)) = ιB (C x) := by
  letI := quadraticCurveQuotientAlgebra n s₀
  let e := originalLocalFourierProductCurveEquiv n s₀ s.ne_zero
  change e (algebraMap (LocalQuotientCurveAlgebra n s₀) A
    (algebraMap L[X] (LocalQuotientCurveAlgebra n s₀) (C x))) = _
  rw [e.commutes]
  exact (quadraticCurveQuotientHom n s₀).commutes x

/-- The exact image of the quadratic root X in X²=sW. -/
theorem originalGeometryProductRingAction_quadraticRoot :
    let root := (Algebra.TensorProduct.includeRight :
      OriginalLocalFourierQuadraticAlgebra s₀ →ₐ[L[X]] A)
        (quadraticKummerGenerator (C s₀ * X))
    act root = ι (C (ξ : L)) * root := by
  dsimp only
  letI := quadraticCurveQuotientAlgebra n s₀
  let e := originalLocalFourierProductCurveEquiv n s₀ s.ne_zero
  let root := (Algebra.TensorProduct.includeRight :
    OriginalLocalFourierQuadraticAlgebra s₀ →ₐ[L[X]] A)
      (quadraticKummerGenerator (C s₀ * X))
  apply e.injective
  change e (e.symm (actB (e root))) = e (ι (C (ξ : L)) * root)
  rw [e.apply_symm_apply, map_mul, originalGeometryProductEquiv_constant,
    originalLocalFourierProductCurveEquiv_root]
  change actB (ιB X) = ιB (C (ξ : L)) * ιB X
  rw [originalGeometryQuadraticRingAction_base, originalGeometryPolynomialAction_apply,
    Polynomial.map_X, X_comp, map_mul]

/-- The exact image of the original cubic ordinate Y. -/
theorem originalGeometryProductRingAction_cubicRoot :
    act (algebraMap (LocalQuotientCurveAlgebra n s₀) A (localQuotientCurveY n s₀)) =
      algebraMap (LocalQuotientCurveAlgebra n s₀) A (localQuotientCurveY n s₀) := by
  letI := quadraticCurveQuotientAlgebra n s₀
  let e := originalLocalFourierProductCurveEquiv n s₀ s.ne_zero
  apply e.injective
  change e (e.symm (actB
    (e (algebraMap (LocalQuotientCurveAlgebra n s₀) A (localQuotientCurveY n s₀))))) =
      e (algebraMap (LocalQuotientCurveAlgebra n s₀) A (localQuotientCurveY n s₀))
  rw [e.apply_symm_apply, e.commutes]
  change actB (quadraticCurveQuotientHom n s₀ (localQuotientCurveY n s₀)) =
    quadraticCurveQuotientHom n s₀ (localQuotientCurveY n s₀)
  rw [quadraticCurveQuotientHom_Y, originalGeometryQuadraticRingAction_cubicRoot]

/-- On the exact common polynomial input line, W is multiplied by η⁻ᵃ. -/
theorem originalGeometryProductRingAction_input :
    act (ι X) = ι (C (ω : L) * X) := by
  letI := quadraticCurveQuotientAlgebra n s₀
  let e := originalLocalFourierProductCurveEquiv n s₀ s.ne_zero
  have hX : e (ι X) = ιB (C s₀⁻¹ * X^2) := by
    change e (algebraMap (LocalQuotientCurveAlgebra n s₀) A (localQuotientCurveX n s₀)) = _
    rw [e.commutes]
    change quadraticCurveQuotientHom n s₀ (localQuotientCurveX n s₀) = _
    rw [quadraticCurveQuotientHom_X, map_mul, map_pow]
    rfl
  have hunit : (η * s)⁻¹ * ξ^2 = ω * s⁻¹ := by
    rw [localStalkKummerCovariance n η hη]
    group
    exact mul_comm _ _
  have hc : (σ s₀)⁻¹ * (ξ : L)^2 = (ω : L) * s₀⁻¹ := by
    rw [hσ]
    exact_mod_cast congrArg (fun u : Lˣ => (u : L)) hunit
  apply e.injective
  change e (e.symm (actB (e (ι X)))) = _
  rw [e.apply_symm_apply, map_mul, map_mul, originalGeometryProductEquiv_constant, hX]
  rw [originalGeometryQuadraticRingAction_base, originalGeometryPolynomialAction_apply]
  have hc' : ((σ : L →+* L) s₀)⁻¹ * (ξ : L)^2 = (ω : L) * s₀⁻¹ := hc
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    map_inv₀, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
  rw [← mul_assoc, ← C_mul, hc']
  simp only [C_mul, map_mul, mul_assoc]

end Ree.LaurentTower
