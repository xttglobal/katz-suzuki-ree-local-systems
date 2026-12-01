/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeTransitionData
import Ladic.PrimeASTorsorAlgebra

/-! Coordinate compatibility between the residue deck maps and the
affine arrows of the proper Gaussian curves. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial AlgebraicGeometry CategoryTheory Ladic.GaussianProper
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (k : Type) [Field k] [CharP k 3]
local notation "R" => k[X]
local notation "B" => QuadraticASCurveAlgebra k
local notation "AA" => AffineAlgebra k

abbrev reeGaussianResidueRingAction (s : Bool) (d : ZMod 3) : B ≃+* B :=
  reeGaussianASAction (X^2 : R) (reeSignedPolynomial (RingEquiv.refl k) s)
    (reeSignedPolynomial_square k s) d

private theorem signed_X (s : Bool) :
    reeSignedPolynomial (RingEquiv.refl k) s (X : R) = if s then -X else X := by
  cases s
  · change (X : R).map (RingHom.id k) = X
    exact Polynomial.map_X _
  · change unitGaussCoupledPolynomialEquiv (RingEquiv.refl k) (X : R) = -X
    rw [unitGaussCoupledPolynomial_apply, Polynomial.map_X, Polynomial.X_comp]

theorem reeGaussianResidueRingAction_X (s : Bool) (d : ZMod 3) :
    reeGaussianResidueRingAction k s d (quadraticASCurveX k) =
      if s then -quadraticASCurveX k else quadraticASCurveX k := by
  rw [quadraticASCurveX, reeGaussianResidueRingAction, reeGaussianASAction_base, signed_X]
  cases s <;> simp

private theorem constant_poly (d : ZMod 3) :
    primeASConstant 3 (A := R) d = C (primeASConstant 3 (A := k) d) :=
  (primeASConstant_natural 3 (Polynomial.C : k →+* R) d).symm

theorem reeGaussianResidueRingAction_Y (s : Bool) (d : ZMod 3) :
    reeGaussianResidueRingAction k s d (quadraticASCurveY k) =
      quadraticASCurveY k + algebraMap k B (primeASConstant 3 d) := by
  rw [quadraticASCurveY, reeGaussianResidueRingAction, reeGaussianASAction_root, constant_poly]
  rfl

private theorem gaussian_scalar (s : Bool) (d : ZMod 3) (x : k) :
    reeGaussianResidueRingAction k s d (algebraMap k B x) = algebraMap k B x := by
  change reeGaussianASAction (X^2 : R) _ _ d (algebraMap R B (C x)) =
    algebraMap R B (C x)
  rw [reeGaussianASAction_base, reeSignedPolynomial_constant]

private theorem affineCubic_X (d : Multiplicative (ZMod 3)) :
    affineCubicDeckRing d (quadraticKummerGenerator (X^3-X : R)) =
      quadraticKummerGenerator (X^3-X : R) := by
  simp only [affineCubicDeckRing, quadraticKummerGenerator,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

private theorem affineCubic_base (d : Multiplicative (ZMod 3)) (p : R) :
    affineCubicDeckRing d (algebraMap R AA p) =
      algebraMap R AA (p.comp (X + C (primeASConstant 3 d.toAdd))) := by
  simp only [affineCubicDeckRing, AdjoinRoot.algebraMap_eq, AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_of]
  rfl

private theorem affineCubic_Y (d : Multiplicative (ZMod 3)) :
    affineCubicDeckRing d (algebraMap R AA X) =
      algebraMap R AA X + algebraMap k AA (primeASConstant 3 d.toAdd) := by
  rw [affineCubic_base, X_comp, map_add]
  rfl

private theorem affineReflection_X :
    quadraticKummerDeckEquiv (X^3-X : R) (-1) (quadraticKummerGenerator (X^3-X : R)) =
      -(quadraticKummerGenerator (X^3-X : R)) := by
  change quadraticKummerDeck (X^3-X : R) (-1) (quadraticKummerGenerator (X^3-X : R)) = _
  rw [quadraticKummerDeck_generator]
  norm_num

private def affineAsAlgHom (s : Bool) (d : Multiplicative (ZMod 3)) : AA →ₐ[k] AA :=
  if s then ((quadraticKummerDeckEquiv (X^3-X : R) (-1)).toAlgHom.restrictScalars k).comp
    (affineCubicDeckRing d).toAlgHom
  else (affineCubicDeckRing d).toAlgHom

private theorem affineAsAlgHom_ring (s : Bool) (d : Multiplicative (ZMod 3)) :
    (affineAsAlgHom k s d).toRingHom = reeGaussianCompactRingAction (k := k) s d := by
  cases s <;> rfl

/-- The Gaussian residue action and proper affine action have the same
abscissa and ordinate in the identification. -/
theorem reeGaussianResidue_affineCompatibility (s : Bool) (d : ZMod 3) (x : B) :
    (asAffineEquiv (K := k)) (reeGaussianResidueRingAction k s d x) =
      reeGaussianCompactRingAction (k := k) s (Multiplicative.ofAdd d) (asAffineEquiv x) := by
  let f : B →ₐ[k] B :=
    { toRingHom := (reeGaussianResidueRingAction k s d).toRingHom
      commutes' := gaussian_scalar k s d }
  let g := affineAsAlgHom k s (Multiplicative.ofAdd d)
  let e := asAffineEquiv (K := k)
  have h : e.toAlgHom.comp f = g.comp e.toAlgHom := by
    apply quadraticASCurve_hom_ext
    · change e (reeGaussianResidueRingAction k s d (quadraticASCurveX k)) = g (e (quadraticASCurveX k))
      rw [reeGaussianResidueRingAction_X, asAffineEquiv_X]
      cases s
      · change e (quadraticASCurveX k) =
          affineCubicDeckRing (Multiplicative.ofAdd d) (quadraticKummerGenerator (X^3-X : R))
        rw [asAffineEquiv_X, affineCubic_X]
      · change e (-quadraticASCurveX k) = quadraticKummerDeckEquiv (X^3-X : R) (-1)
          (affineCubicDeckRing (Multiplicative.ofAdd d) (quadraticKummerGenerator (X^3-X : R)))
        rw [map_neg, asAffineEquiv_X, affineCubic_X, affineReflection_X]
    · change e (reeGaussianResidueRingAction k s d (quadraticASCurveY k)) = g (e (quadraticASCurveY k))
      rw [reeGaussianResidueRingAction_Y, map_add, asAffineEquiv_Y, e.commutes]
      cases s
      · change _ = affineCubicDeckRing (Multiplicative.ofAdd d) (algebraMap R AA X)
        rw [affineCubic_Y]
        rfl
      · change _ = quadraticKummerDeckEquiv (X^3-X : R) (-1)
          (affineCubicDeckRing (Multiplicative.ofAdd d) (algebraMap R AA X))
        rw [affineCubic_Y, map_add, AlgEquiv.commutes]
        congr 1
        exact (((quadraticKummerDeckEquiv (X^3-X : R) (-1)).restrictScalars k).commutes _).symm
  rw [← affineAsAlgHom_ring]
  exact DFunLike.congr_fun h x

local notation "AC" => PrimeASAlgebra 3 (X : R)
local notation "AQ" => QuadraticKummerAlgebra (X : R)
local notation "cubic" => primeASGenerator 3 (X : R) ⊗ₜ[R] (1 : AQ)
local notation "quad" => (1 : AC) ⊗ₜ[R] quadraticKummerGenerator (X : R)

private theorem origin_scalar (s : Bool) (d : ZMod 3) (x : k) :
    reeOriginResidueTransition (k := k) s d (algebraMap k (OriginResidue k) x) =
      algebraMap k (OriginResidue k) x := by
  change reeOriginResidueTransition (k := k) s d (algebraMap R (OriginResidue k) (C x)) =
    algebraMap R (OriginResidue k) (C x)
  rw [reeOriginResidueTransition_base, reeSignedPolynomial_constant]

private theorem origin_quad (s : Bool) (d : ZMod 3) :
    reeOriginResidueTransition (k := k) s d quad = if s then -quad else quad := by
  rw [reeOriginResidueTransition, reeSemilinearTensorEquiv_tmul, map_one, reeGaussianKummerAction_root]
  cases s
  · rfl
  · simp only [if_true, TensorProduct.tmul_neg, TensorProduct.neg_tmul]

private theorem origin_cubic (s : Bool) (d : ZMod 3) :
    reeOriginResidueTransition (k := k) s d cubic =
      cubic + algebraMap k (OriginResidue k) (primeASConstant 3 d) := by
  rw [reeOriginResidueTransition, reeSemilinearTensorEquiv_tmul, reeGaussianASAction_root,
    map_one, TensorProduct.add_tmul, constant_poly]
  rfl

/-- The action at the origin becomes the same reflection and cubic
translation as the critical charts under the eliminator. -/
theorem reeOriginResidueGaussianCompatibility (s : Bool) (d : ZMod 3) (x : OriginResidue k) :
    originResidueGaussianEquiv k (reeOriginResidueTransition (k := k) s d x) =
      reeGaussianResidueRingAction k s d (originResidueGaussianEquiv k x) := by
  let e := originResidueGaussianEquiv k
  let f : OriginResidue k →ₐ[k] OriginResidue k :=
    { toRingHom := (reeOriginResidueTransition (k := k) s d).toRingHom
      commutes' := origin_scalar k s d }
  let g : B →ₐ[k] B :=
    { toRingHom := (reeGaussianResidueRingAction k s d).toRingHom
      commutes' := gaussian_scalar k s d }
  have hx : e.symm (quadraticASCurveX k) = quad :=
    e.symm_apply_eq.mpr (originResidueGaussianEquiv_X k).symm
  have hy : e.symm (quadraticASCurveY k) = cubic :=
    e.symm_apply_eq.mpr (originResidueGaussianEquiv_Y k).symm
  have h : (e.toAlgHom.comp f).comp e.symm.toAlgHom = g := by
    apply quadraticASCurve_hom_ext
    · change e (reeOriginResidueTransition (k := k) s d (e.symm (quadraticASCurveX k))) =
        reeGaussianResidueRingAction k s d (quadraticASCurveX k)
      rw [hx, origin_quad, reeGaussianResidueRingAction_X]
      cases s
      · exact originResidueGaussianEquiv_X k
      · rw [if_pos rfl, if_pos rfl, map_neg, originResidueGaussianEquiv_X]
    · change e (reeOriginResidueTransition (k := k) s d (e.symm (quadraticASCurveY k))) =
        reeGaussianResidueRingAction k s d (quadraticASCurveY k)
      rw [hy, origin_cubic, map_add, originResidueGaussianEquiv_Y,
        e.commutes, reeGaussianResidueRingAction_Y]
  have p := DFunLike.congr_fun h (e x)
  change e (reeOriginResidueTransition (k := k) s d (e.symm (e x))) =
    reeGaussianResidueRingAction k s d (e x) at p
  rw [e.symm_apply_apply] at p
  exact p

end Ree.LaurentTower
