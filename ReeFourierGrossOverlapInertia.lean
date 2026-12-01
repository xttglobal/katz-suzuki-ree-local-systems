/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossOverlapCoordinates
import ReeFourierGrossOpenInertia
import ReeStalkCoordinates

/-! The localized semilinear action has the precise coordinate multipliers
on the common overlap used by the Fourier stalk. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory AlgebraicGeometry Ladic Polynomial
open Ree.InfinityChart Ree.LaurentTower
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s η : Kˣ) (σ : K ≃+* K)
variable (hs : σ (s : K) = ((η * s : Kˣ) : K)) (hη : η ^ (q n - 1) = 1)
local notation "O" => OverlapAlgebra n (s : K)
local notation "B" => QuadraticLocalCurveAlgebra n (s : K)
local notation "α" => overlapInertiaRingMap n s η σ hs hη
local notation "β" => originalGeometryQuadraticRingAction n σ s η hs hη
local notation "i" => affineToOverlapAlg n (s : K)
local notation "coeff" => algebraMap K O
local notation "w" => originalFourierProperOverlapQuotientRingHom n s (LaurentPolynomial.T 1)
local notation "x" => (i) (quadraticLocalCurveX n (s : K))
local notation "y" => (i) (quadraticLocalCurveY n (s : K))

theorem overlapInput_constant (c : K) :
    originalFourierProperOverlapQuotientRingHom n s (LaurentPolynomial.C c) = coeff c := by
  change algebraMap (LaurentPolynomial K) O
      (LaurentPolynomial.invert (originalLocalFourierQuadraticLaurentMap s
        (LaurentPolynomial.C c))) = _
  rw [originalLocalFourierQuadraticLaurentMap_C, LaurentPolynomial.invert_C]
  rfl

theorem overlapInput_coordinate : w = coeff (s : K)⁻¹ * x ^ 2 := by
  change algebraMap (LaurentPolynomial K) O
      (LaurentPolynomial.invert (originalLocalFourierQuadraticLaurentMap s
        (LaurentPolynomial.T 1))) = _
  rw [originalLocalFourierQuadraticLaurentMap_T, map_mul, LaurentPolynomial.invert_C,
    map_pow, LaurentPolynomial.invert_T, map_mul, map_pow, affineToOverlapAlg_X,
    Units.val_inv_eq_inv_val]
  rfl

theorem overlapInertia_constant (c : K) : α (coeff c) = coeff (σ c) := by
  have h (a : K) : i (algebraMap K B a) = coeff a := (i).commutes a
  rw [← h c, overlapInertiaRingMap_affine, ← h (σ c)]
  congr 1
  change β ((algebraMap K[X] B) (C c)) = (algebraMap K[X] B) (C (σ c))
  rw [originalGeometryQuadraticRingAction_base, originalGeometryPolynomialAction_apply,
    Polynomial.map_C, C_comp]
  rfl

theorem overlapInertia_quadraticRoot :
    α x = coeff (↑(η ^ (a n * ((e n - 1) / 2))) : K) * x := by
  rw [overlapInertiaRingMap_affine]
  have h (c : K) : i (algebraMap K B c) = coeff c := (i).commutes c
  have hx : β (quadraticLocalCurveX n (s : K)) =
      (algebraMap K B) (↑(η ^ (a n * ((e n - 1) / 2))) : K) * quadraticLocalCurveX n (s : K) := by
    change β ((algebraMap K[X] B) X) = _
    rw [originalGeometryQuadraticRingAction_base, originalGeometryPolynomialAction_apply,
      Polynomial.map_X, X_comp, map_mul]
    rfl
  rw [hx, map_mul, h]

theorem overlapInertia_cubicRoot : α y = y := by
  rw [overlapInertiaRingMap_affine, originalGeometryQuadraticRingAction_cubicRoot]

theorem overlapInertia_input :
    α w = coeff (↑((η ^ a n)⁻¹ : Kˣ) : K) * w := by
  rw [overlapInput_coordinate n s, map_mul, map_pow, overlapInertia_constant,
    overlapInertia_quadraticRoot, mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
  have hu : (η * s)⁻¹ * (η ^ (a n * ((e n - 1) / 2))) ^ 2 = (η ^ a n)⁻¹ * s⁻¹ := by
    rw [localStalkKummerCovariance n η hη]
    group
    exact mul_comm _ _
  have hu' : (σ (s : K))⁻¹ * (↑(η ^ (a n * ((e n - 1) / 2))) : K) ^ 2 =
      (↑((η ^ a n)⁻¹ : Kˣ) : K) * (s : K)⁻¹ := by
    rw [hs]
    exact_mod_cast congrArg (fun z : Kˣ => (z : K)) hu
  rw [map_inv₀, hu', map_mul, mul_assoc]

/-- The pullback of the original total Kummer root x₁ and integration
coordinate z is fixed. The original cubic root is also fixed. -/
theorem overlapInertia_originalGenerators :
    α ((coeff (s : K)) ^ a n * w) = (coeff (s : K)) ^ a n * w ∧
      α (x * w ^ ((e n - 1) / 2)) = x * w ^ ((e n - 1) / 2) ∧ α y = y := by
  have hh : α (coeff (s : K)) = coeff ((η * s : Kˣ) : K) := by rw [overlapInertia_constant, hs]
  exact localStalkOriginalGenerators n s η α w x y hh
    (overlapInertia_input n s η σ hs hη)
    (overlapInertia_quadraticRoot n s η σ hs hη)
    (overlapInertia_cubicRoot n s η σ hs hη)

end Ree.FourierGrossStalk
