/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASGaussianPointIdeals

/-! The horizontal chord on the Gaussian elliptic curve contains
precisely the three cubic translates. Its group law therefore gives the
cubic norm-zero relation. -/
noncomputable section
namespace Ladic
open WeierstrassCurve Affine Polynomial
open scoped Classical
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem gaussianEquation (x y : K) :
    (quadraticASWeierstrass K).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  simp only [Affine.equation_iff, quadraticASWeierstrass, zero_mul, zero_add,
    mul_zero, add_zero, neg_one_mul, sub_eq_add_neg]

private theorem gaussianShiftNonsingular (c : K) (hc : c ^ 3 = c) {x y : K}
    (h : (quadraticASWeierstrass K).toAffine.Nonsingular x y) :
    (quadraticASWeierstrass K).toAffine.Nonsingular (x - c) y := by
  apply (quadraticASWeierstrass K).toAffine.equation_iff_nonsingular.mp
  apply (gaussianEquation (x - c) y).mpr
  have he := (gaussianEquation x y).mp h.1
  linear_combination he + (x ^ 2 * c - x * c ^ 2) * (CharP.cast_eq_zero K 3) + hc

def quadraticASEllipticCubicPoint (d : Multiplicative (ZMod 3)) :
    (quadraticASWeierstrass K).toAffine.Point → (quadraticASWeierstrass K).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (x - primeASConstant 3 d.toAdd) y
      (gaussianShiftNonsingular _ (primeASConstant_pow 3 d.toAdd) h)

theorem quadraticASEllipticCubicPoint_norm_zero
    (d : Multiplicative (ZMod 3)) (hd : d ≠ 1)
    (P : (quadraticASWeierstrass K).toAffine.Point) :
    P + quadraticASEllipticCubicPoint d P + quadraticASEllipticCubicPoint d⁻¹ P = 0 := by
  cases P with
  | zero =>
    change (0 : (quadraticASWeierstrass K).toAffine.Point) + 0 + 0 = 0
    simp only [zero_add]
  | some x y h =>
    let c := primeASConstant 3 (A := K) d.toAdd
    have hc : c ≠ 0 := by
      intro hz
      have hz' : primeASConstant 3 (A := K) d.toAdd = primeASConstant 3 0 :=
        hz.trans (map_zero _).symm
      have hd0 := (primeASConstant 3 (A := K)).injective hz'
      exact hd (congrArg Multiplicative.ofAdd hd0)
    have hx : x ≠ x - c := by
      intro hh
      exact hc (by linear_combination hh)
    let W := (quadraticASWeierstrass K).toAffine
    have hs : W.slope x (x - c) y y = 0 := by
      rw [Affine.slope_of_X_ne hx, sub_self, zero_div]
    have hX : W.addX x (x - c) (W.slope x (x - c) y y) = x + c := by
      rw [hs]
      dsimp only [W, Affine.addX, quadraticASWeierstrass]
      linear_combination -(x * (CharP.cast_eq_zero K 3))
    have hY : W.addY x (x - c) y (W.slope x (x - c) y y) = -y := by
      rw [Affine.addY, quadraticASWeierstrass_negY, Affine.negAddY, hs]
      simp only [zero_mul, zero_add]
    have he : Point.some x y h + quadraticASEllipticCubicPoint d (Point.some x y h) =
        -quadraticASEllipticCubicPoint d⁻¹ (Point.some x y h) := by
      change Point.some x y h + Point.some (x - c) y _ = -Point.some
        (x - primeASConstant 3 (A := K) (-d.toAdd)) y _
      rw [Point.add_of_X_ne hx, Point.neg_some]
      simp only [Point.some.injEq]
      constructor
      · rw [hX, map_neg, sub_neg_eq_add]
      · rw [quadraticASWeierstrass_negY]
        exact hY
    rw [he, neg_add_cancel]

namespace GaussianProper
variable [IsAlgClosed K]

theorem affinePointClass_cubic (d : Multiplicative (ZMod 3))
    (P : (quadraticASWeierstrass K).toAffine.Point) :
    (ClassGroup.mulEquiv (affineCubicDeckRing d).toRingEquiv).toAdditive
        (ellipticAffineClassEquiv P) =
      ellipticAffineClassEquiv (quadraticASEllipticCubicPoint d P) := by
  cases P with
  | zero =>
    change (ClassGroup.mulEquiv (affineCubicDeckRing d).toRingEquiv).toAdditive
      (ellipticAffineClassEquiv (0 : (quadraticASWeierstrass K).toAffine.Point)) =
        ellipticAffineClassEquiv (0 : (quadraticASWeierstrass K).toAffine.Point)
    simp only [map_zero]
  | some x y h =>
    rw [ellipticAffineClassEquiv_some]
    change Additive.ofMul (ClassGroup.mulEquiv (affineCubicDeckRing d).toRingEquiv
      (ClassGroup.mk0 ⟨affinePointIdeal x y, _⟩)) = _
    rw [classGroupMulEquiv_integralIdeal (affineCubicDeckRing d).toRingEquiv
      (affinePointIdeal x y) (affinePointIdeal (x - primeASConstant 3 d.toAdd) y)
      _ (mem_nonZeroDivisors_iff_ne_zero.mpr (affinePointIdeal_ne_zero _ _))
      (affinePointIdeal_cubic d x y)]
    exact (ellipticAffineClassEquiv_some
      (gaussianShiftNonsingular _ (primeASConstant_pow 3 d.toAdd) h)).symm

theorem affineClass_cubic_norm_zero (d : Multiplicative (ZMod 3)) (hd : d ≠ 1)
    (x : Additive (ClassGroup (AffineAlgebra K))) :
    x + (ClassGroup.mulEquiv (affineCubicDeckRing d).toRingEquiv).toAdditive x +
      (ClassGroup.mulEquiv (affineCubicDeckRing d⁻¹).toRingEquiv).toAdditive x = 0 := by
  obtain ⟨P, rfl⟩ := (ellipticAffineClassEquiv (K := K)).surjective x
  rw [affinePointClass_cubic, affinePointClass_cubic, ← map_add, ← map_add]
  exact (congrArg (ellipticAffineClassEquiv (K := K))
    (quadraticASEllipticCubicPoint_norm_zero d hd P)).trans (map_zero _)

end GaussianProper
end Ladic
