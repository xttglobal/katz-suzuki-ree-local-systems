/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperPicardRestriction
import Ladic.QuadraticASProperCubicDeck
import Ladic.ClassGroupIntegralIdealRingEquiv

/-! Point-divisor classes in the Gaussian affine chart, and the integral
ideal image under cubic deck translation. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial WeierstrassCurve.Affine
open scoped Classical nonZeroDivisors
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 3]

private theorem ellipticToAffine_X :
    (affineEllipticEquiv K).symm (quadraticASEllipticX K) =
      algebraMap K[X] (AffineAlgebra K) X := by
  change asAffineEquiv ((quadraticASCurveEllipticEquiv K).symm (quadraticASEllipticX K)) = _
  rw [← quadraticASCurveEllipticEquiv_Y, AlgEquiv.symm_apply_apply, asAffineEquiv_Y]

private theorem ellipticToAffine_Y :
    (affineEllipticEquiv K).symm (quadraticASEllipticY K) =
      quadraticKummerGenerator (X ^ 3 - X : K[X]) := by
  change asAffineEquiv ((quadraticASCurveEllipticEquiv K).symm (quadraticASEllipticY K)) = _
  rw [← quadraticASCurveEllipticEquiv_X, AlgEquiv.symm_apply_apply, asAffineEquiv_X]

def affinePointIdeal (x y : K) : Ideal (AffineAlgebra K) :=
  Ideal.span {algebraMap K[X] (AffineAlgebra K) (X - C x),
    quadraticKummerGenerator (X ^ 3 - X : K[X]) - algebraMap K (AffineAlgebra K) y}

theorem affinePointIdeal_ne_zero (x y : K) : affinePointIdeal x y ≠ 0 := by
  intro hz
  have hm : algebraMap K[X] (AffineAlgebra K) (X - C x) ∈ affinePointIdeal x y :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [hz] at hm
  change _ ∈ (⊥ : Ideal (AffineAlgebra K)) at hm
  rw [Ideal.mem_bot] at hm
  have hx : (X - C x : K[X]) ≠ 0 := X_sub_C_ne_zero x
  exact hx ((FaithfulSMul.algebraMap_injective K[X] (AffineAlgebra K))
    (hm.trans (map_zero _).symm))

private theorem nativeXClass (x : K) :
    CoordinateRing.XClass (quadraticASWeierstrass K).toAffine x =
      quadraticASEllipticX K - algebraMap K (QuadraticASEllipticAlgebra K) x := by
  change algebraMap K[X] (QuadraticASEllipticAlgebra K) (X - C x) = _
  rw [map_sub]
  rfl

private theorem nativeYClass (y : K) :
    CoordinateRing.YClass (quadraticASWeierstrass K).toAffine (C y) =
      quadraticASEllipticY K - algebraMap K (QuadraticASEllipticAlgebra K) y := by
  simp only [CoordinateRing.YClass, map_sub, AdjoinRoot.mk_C]
  rfl

theorem ellipticPointIdeal_to_affine (x y : K) :
    (CoordinateRing.XYIdeal (quadraticASWeierstrass K).toAffine x (C y)).map
      (affineEllipticEquiv K).symm.toRingHom = affinePointIdeal x y := by
  rw [CoordinateRing.XYIdeal, Ideal.map_span, Set.image_pair]
  rw [nativeXClass, nativeYClass]
  change Ideal.span
      {(affineEllipticEquiv K).symm (quadraticASEllipticX K -
          algebraMap K (QuadraticASEllipticAlgebra K) x),
        (affineEllipticEquiv K).symm (quadraticASEllipticY K -
          algebraMap K (QuadraticASEllipticAlgebra K) y)} = _
  rw [map_sub, map_sub, ellipticToAffine_X, ellipticToAffine_Y,
    AlgEquiv.commutes, AlgEquiv.commutes]
  rw [affinePointIdeal, map_sub]
  rfl

variable [IsAlgClosed K]

theorem ellipticAffineClassEquiv_some {x y : K}
    (h : (quadraticASWeierstrass K).toAffine.Nonsingular x y) :
    ellipticAffineClassEquiv (Point.some x y h) = Additive.ofMul
      (ClassGroup.mk0 ⟨affinePointIdeal x y,
        mem_nonZeroDivisors_iff_ne_zero.mpr (affinePointIdeal_ne_zero x y)⟩) := by
  let W := (quadraticASWeierstrass K).toAffine
  let I := CoordinateRing.XYIdeal W x (C y)
  have hI : I ≠ 0 := by
    intro hz
    have hm : CoordinateRing.XClass W x ∈ I := Ideal.subset_span (Set.mem_insert _ _)
    rw [hz] at hm
    change _ ∈ (⊥ : Ideal W.CoordinateRing) at hm
    rw [Ideal.mem_bot] at hm
    exact CoordinateRing.XClass_ne_zero x hm
  have hp : Point.toClass (Point.some x y h) = Additive.ofMul
      (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩) := by
    change ClassGroup.mk W.FunctionField (CoordinateRing.XYIdeal' (W := W) h) = _
    rw [← ClassGroup.mk_mk0 W.FunctionField]
    apply congrArg (ClassGroup.mk W.FunctionField)
    apply Units.ext
    exact CoordinateRing.XYIdeal'_eq h
  change (ClassGroup.mulEquiv (affineEllipticEquiv K).symm.toRingEquiv).toAdditive
    (Point.toClass (Point.some x y h)) = _
  rw [hp]
  exact congrArg Additive.ofMul (classGroupMulEquiv_integralIdeal
    (affineEllipticEquiv K).symm.toRingEquiv I (affinePointIdeal x y)
    (mem_nonZeroDivisors_iff_ne_zero.mpr hI)
    (mem_nonZeroDivisors_iff_ne_zero.mpr (affinePointIdeal_ne_zero x y))
    (ellipticPointIdeal_to_affine x y))

private theorem cubicBase (d : Multiplicative (ZMod 3)) (p : K[X]) :
    affineCubicDeckRing d (algebraMap K[X] (AffineAlgebra K) p) =
      algebraMap K[X] (AffineAlgebra K) (p.comp (X + C (primeASConstant 3 d.toAdd))) := by
  simp only [affineCubicDeckRing, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_of]
  rfl

private theorem cubicRoot (d : Multiplicative (ZMod 3)) :
    affineCubicDeckRing d (quadraticKummerGenerator (X ^ 3 - X : K[X])) =
      quadraticKummerGenerator (X ^ 3 - X : K[X]) := by
  simp only [affineCubicDeckRing, quadraticKummerGenerator,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

theorem affinePointIdeal_cubic (d : Multiplicative (ZMod 3)) (x y : K) :
    (affinePointIdeal x y).map (affineCubicDeckRing d).toRingHom =
      affinePointIdeal (x - primeASConstant 3 d.toAdd) y := by
  rw [affinePointIdeal, Ideal.map_span, Set.image_pair]
  change Ideal.span
      {affineCubicDeckRing d (algebraMap K[X] (AffineAlgebra K) (X - C x)),
        affineCubicDeckRing d (quadraticKummerGenerator (X ^ 3 - X : K[X]) -
          algebraMap K (AffineAlgebra K) y)} = _
  rw [cubicBase, map_sub, cubicRoot, AlgEquiv.commutes,
    sub_comp, X_comp, C_comp]
  have he : X + C (primeASConstant 3 (A := K) d.toAdd) - C x =
      X - C (x - primeASConstant 3 d.toAdd) := by rw [C_sub]; ring
  rw [he]
  rfl

end Ladic.GaussianProper
