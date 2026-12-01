/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASCurveReflection
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/- The Gaussian special fibre is the elliptic curve y²=x³-x, with its
coordinate ring obtained by interchanging the AS coordinates. -/
noncomputable section
namespace Ladic
open Polynomial
open scoped Polynomial.Bivariate
set_option autoImplicit false
variable (K : Type*) [Field K] [CharP K 3]

def quadraticASWeierstrass : WeierstrassCurve K := ⟨0, 0, 0, -1, 0⟩

theorem quadraticASWeierstrass_discriminant : (quadraticASWeierstrass K).Δ = 1 := by
  have hd : (quadraticASWeierstrass K).Δ = 64 := by
    norm_num [quadraticASWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [hd]
  linear_combination 21 * (CharP.cast_eq_zero K 3)

instance quadraticASWeierstrass_isElliptic : (quadraticASWeierstrass K).IsElliptic where
  isUnit := (quadraticASWeierstrass_discriminant K).symm ▸ isUnit_one

theorem quadraticASWeierstrass_polynomial :
    WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K) = Y ^ 2 - C (X ^ 3 - X) := by
  simp only [WeierstrassCurve.Affine.polynomial, quadraticASWeierstrass,
    C_0, C_neg, C_1, zero_mul, zero_add, mul_zero, add_zero, neg_one_mul, sub_eq_add_neg]

abbrev QuadraticASEllipticAlgebra := WeierstrassCurve.Affine.CoordinateRing (quadraticASWeierstrass K)

def quadraticASEllipticX : QuadraticASEllipticAlgebra K := algebraMap K[X] _ X
def quadraticASEllipticY : QuadraticASEllipticAlgebra K :=
  AdjoinRoot.root (WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K))

private theorem weierstrassPolynomial_eval₂ {S : Type*} [CommRing S]
    (phi : K[X] →+* S) (y : S) :
    (WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K)).eval₂ phi y =
      y ^ 2 - (phi X ^ 3 - phi X) := by
  rw [quadraticASWeierstrass_polynomial]
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_sub, map_pow]

theorem quadraticASElliptic_equation : quadraticASEllipticY K ^ 2 =
    quadraticASEllipticX K ^ 3 - quadraticASEllipticX K := by
  have he := AdjoinRoot.eval₂_root (WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K))
  exact sub_eq_zero.mp ((weierstrassPolynomial_eval₂ K
    (algebraMap K[X] (QuadraticASEllipticAlgebra K)) (quadraticASEllipticY K)).symm.trans he)

private theorem curveToElliptic_root :
    (primeASPolynomial 3 (X ^ 2 : K[X])).eval₂
      (aeval (quadraticASEllipticY K)).toRingHom (quadraticASEllipticX K) = 0 := by
  have hx : (aeval (quadraticASEllipticY K)).toRingHom (X : K[X]) = quadraticASEllipticY K :=
    Polynomial.aeval_X (quadraticASEllipticY K)
  simp only [primeASPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_pow, hx]
  exact sub_eq_zero.mpr (quadraticASElliptic_equation K).symm

private theorem ellipticToCurve_root :
    (WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K)).eval₂
      (aeval (quadraticASCurveY K)).toRingHom (quadraticASCurveX K) = 0 := by
  rw [weierstrassPolynomial_eval₂]
  have hx : (aeval (quadraticASCurveY K)).toRingHom (X : K[X]) = quadraticASCurveY K :=
    Polynomial.aeval_X (quadraticASCurveY K)
  rw [hx]
  exact sub_eq_zero.mpr (quadraticASCurve_equation K).symm

def quadraticASCurveToElliptic : QuadraticASCurveAlgebra K →ₐ[K] QuadraticASEllipticAlgebra K :=
  AdjoinRoot.liftAlgHom (primeASPolynomial 3 (X ^ 2 : K[X]))
    (aeval (quadraticASEllipticY K)) (quadraticASEllipticX K) (curveToElliptic_root K)

def quadraticASEllipticToCurve : QuadraticASEllipticAlgebra K →ₐ[K] QuadraticASCurveAlgebra K :=
  AdjoinRoot.liftAlgHom (WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K))
    (aeval (quadraticASCurveY K)) (quadraticASCurveX K) (ellipticToCurve_root K)

@[simp] theorem quadraticASCurveToElliptic_X :
    quadraticASCurveToElliptic K (quadraticASCurveX K) = quadraticASEllipticY K := by
  exact (AdjoinRoot.liftAlgHom_of (primeASPolynomial 3 (X ^ 2 : K[X]))
    (aeval (quadraticASEllipticY K)) (quadraticASEllipticX K) (curveToElliptic_root K) X).trans
      (Polynomial.aeval_X (quadraticASEllipticY K))

@[simp] theorem quadraticASCurveToElliptic_Y :
    quadraticASCurveToElliptic K (quadraticASCurveY K) = quadraticASEllipticX K := by
  exact AdjoinRoot.liftAlgHom_root (primeASPolynomial 3 (X ^ 2 : K[X]))
    (aeval (quadraticASEllipticY K)) (quadraticASEllipticX K) (curveToElliptic_root K)

@[simp] theorem quadraticASEllipticToCurve_X :
    quadraticASEllipticToCurve K (quadraticASEllipticX K) = quadraticASCurveY K := by
  exact (AdjoinRoot.liftAlgHom_of (WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K))
    (aeval (quadraticASCurveY K)) (quadraticASCurveX K) (ellipticToCurve_root K) X).trans
      (Polynomial.aeval_X (quadraticASCurveY K))

@[simp] theorem quadraticASEllipticToCurve_Y :
    quadraticASEllipticToCurve K (quadraticASEllipticY K) = quadraticASCurveX K := by
  exact AdjoinRoot.liftAlgHom_root (WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K))
    (aeval (quadraticASCurveY K)) (quadraticASCurveX K) (ellipticToCurve_root K)

theorem quadraticASElliptic_hom_ext {B : Type*} [CommRing B] [Algebra K B]
    {f g : QuadraticASEllipticAlgebra K →ₐ[K] B}
    (hx : f (quadraticASEllipticX K) = g (quadraticASEllipticX K))
    (hy : f (quadraticASEllipticY K) = g (quadraticASEllipticY K)) : f = g := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    exact hx
  · exact hy

def quadraticASCurveEllipticEquiv : QuadraticASCurveAlgebra K ≃ₐ[K] QuadraticASEllipticAlgebra K :=
  AlgEquiv.ofAlgHom (quadraticASCurveToElliptic K) (quadraticASEllipticToCurve K)
    (by apply quadraticASElliptic_hom_ext <;> simp)
    (by apply quadraticASCurve_hom_ext <;> simp)

@[simp] theorem quadraticASCurveEllipticEquiv_X :
    quadraticASCurveEllipticEquiv K (quadraticASCurveX K) = quadraticASEllipticY K :=
  quadraticASCurveToElliptic_X K

@[simp] theorem quadraticASCurveEllipticEquiv_Y :
    quadraticASCurveEllipticEquiv K (quadraticASCurveY K) = quadraticASEllipticX K :=
  quadraticASCurveToElliptic_Y K

theorem quadraticASWeierstrass_negY (x y : K) :
    WeierstrassCurve.Affine.negY (quadraticASWeierstrass K) x y = -y := by
  simp only [WeierstrassCurve.Affine.negY, quadraticASWeierstrass, zero_mul, sub_zero]

theorem quadraticASCurveReflection_elliptic_coordinates :
    quadraticASCurveEllipticEquiv K
        (quadraticASCurveReflection K (quadraticASCurveY K)) = quadraticASEllipticX K ∧
      quadraticASCurveEllipticEquiv K
        (quadraticASCurveReflection K (quadraticASCurveX K)) = -quadraticASEllipticY K := by
  simp only [quadraticASCurveReflection_Y, quadraticASCurveReflection_X,
    quadraticASCurveEllipticEquiv_Y, quadraticASCurveEllipticEquiv_X, map_neg, and_self]

end Ladic
