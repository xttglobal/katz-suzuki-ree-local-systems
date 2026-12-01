/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeStalkCoordinates
import Ree.OriginalLocalFourierProductCurve
import Ree.PhaseEvaluationRingHom
import Ladic.AffineLineUnitScalingCohomology

/-! Semilinear maps on the descended affine Ree product cover. The
coefficient field action is accompanied by the exact multipliers of the
original Fourier substitutions. -/
noncomputable section
namespace Ree.LaurentTower

open Polynomial Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable {L : Type} [Field L] (n : ℕ)
variable (σ : L ≃+* L) (s η : Lˣ)
local notation "ξ" => η ^ (a n * ((e n - 1) / 2))

/-- The semilinear coefficient substitution on the quadratic affine line. -/
def originalGeometryPolynomialAction : L[X] ≃+* L[X] :=
  (Polynomial.mapEquiv σ).trans (affineLineUnitScaleEquiv L ξ)

theorem originalGeometryPolynomialAction_apply (p : L[X]) :
    originalGeometryPolynomialAction n σ η p = (p.map σ).comp (C (ξ : L) * X) := rfl

variable [CharP L 3]

/-- The Fourier cubic equation is fixed by the semilinear affine
substitution induced by the original descended integration coordinate. -/
theorem originalGeometryQuadraticPhase_covariant
    (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1) :
    originalGeometryPolynomialAction n σ η (quadraticLocalCubicPhase n (s : L)) =
      quadraticLocalCubicPhase n (s : L) := by
  have hc : (((η * s : Lˣ) : L))⁻¹ * (ξ : L)^2 =
      (((η ^ a n)⁻¹ : Lˣ) : L) * (s : L)⁻¹ := by
    have he : (η * s)⁻¹ * ξ^2 = (η ^ a n)⁻¹ * s⁻¹ := by
      rw [localStalkKummerCovariance n η hη]
      group
      exact mul_comm _ _
    exact_mod_cast congrArg (fun u : Lˣ => (u : L)) he
  have harg : (C (((η * s : Lˣ) : L))⁻¹ * X^2 : L[X]).comp (C (ξ : L) * X) =
      (C (((η ^ a n)⁻¹ : Lˣ) : L) * X).comp (C ((s : L)⁻¹) * X^2) := by
    simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, hc]
  rw [originalGeometryPolynomialAction_apply]
  calc
    _ = ((descentPhase n ((η * s : Lˣ) : L)).comp
        (C (((η * s : Lˣ) : L))⁻¹ * X^2)).comp (C (ξ : L) * X) := by
      rw [← descentPhase_quadratic, Polynomial.map_comp, descentPhase_map]
      have hσ' : (σ : L →+* L) (s : L) = ((η * s : Lˣ) : L) := hσ
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_inv₀, hσ']
    _ = _ := by
      rw [comp_assoc, harg, ← comp_assoc, localStalkCubicCovariance n s η hη, descentPhase_quadratic]

/-- The original semilinear action on the quadratic-coordinate presentation
of the full affine Fourier curve. -/
def originalGeometryQuadraticRingAction
    (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1) :
    QuadraticLocalCurveAlgebra n (s : L) ≃+* QuadraticLocalCurveAlgebra n (s : L) := by
  let p := quadraticLocalCubicPhase n (s : L)
  let r := originalGeometryPolynomialAction n σ η
  refine AdjoinRoot.mapRingEquiv r (primeASPolynomial 3 p) (primeASPolynomial 3 p) ?_
  simp only [primeASPolynomial, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  change Associated (X^3 - X - C (originalGeometryPolynomialAction n σ η p)) (X^3 - X - C p)
  rw [originalGeometryQuadraticPhase_covariant n σ s η hσ hη]

/-- The affine semilinear map covers its polynomial-coordinate action. -/
theorem originalGeometryQuadraticRingAction_base
    (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1) (f : L[X]) :
    originalGeometryQuadraticRingAction n σ s η hσ hη
      (algebraMap L[X] (QuadraticLocalCurveAlgebra n (s : L)) f) =
      algebraMap L[X] (QuadraticLocalCurveAlgebra n (s : L))
        (originalGeometryPolynomialAction n σ η f) := by
  simp only [originalGeometryQuadraticRingAction, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  rfl

/-- The cubic root variable is fixed by the semilinear map. -/
theorem originalGeometryQuadraticRingAction_cubicRoot
    (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1) :
    originalGeometryQuadraticRingAction n σ s η hσ hη (quadraticLocalCurveY n (s : L)) =
      quadraticLocalCurveY n (s : L) := by
  simp only [originalGeometryQuadraticRingAction, quadraticLocalCurveY, primeASGenerator,
    AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_root]

/-- The ring automorphism on the affine product. -/
def originalGeometryProductRingAction
    (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1) :
    OriginalLocalFourierProductAlgebra n (s : L) ≃+* OriginalLocalFourierProductAlgebra n (s : L) := by
  letI := quadraticCurveQuotientAlgebra n (s : L)
  let i := (originalLocalFourierProductCurveEquiv n (s : L) s.ne_zero).toRingEquiv
  exact i.trans ((originalGeometryQuadraticRingAction n σ s η hσ hη).trans i.symm)

end Ree.LaurentTower
