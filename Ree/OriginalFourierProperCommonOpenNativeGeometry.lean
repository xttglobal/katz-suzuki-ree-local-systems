/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalFourierProperCoverNativeDeckProjection
import Ree.OriginalLocalFourierQuadraticCartesian

/-! The same-original proper double-map/common-open Cartesian square and its
geometric reflection comparison. -/

noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalFourierProperNativeCommonOpenInclusion (n : ℕ) (s : K) (hs : s ≠ 0) :
    overlap n s ⟶ gluedCurve n s hs := toAffine n s ≫ affineInclusion n s hs

theorem originalFourierProperCommonOpenDouble_cartesian (n : ℕ) (s : Kˣ) :
    IsPullback (originalFourierProperNativeCommonOpenInclusion n (s : K) s.ne_zero)
      (overlapProjection n (s : K) ≫ originalFourierQuadraticOverlapMap s)
      (originalFourierProperCubicDoubleMap n s)
      (RationalBase.negative (K := K) ≫ RationalBase.affine) :=
  ((affineOverlap_cartesian n (s : K)).paste_horiz
      (cubicMap_affine_cartesian n (s : K) s.ne_zero)).paste_vert
    ((originalFourierQuadraticAffineOverlap_cartesian s).paste_horiz
      (originalFourierQuadraticCompactification_affine_cartesian s))

theorem originalFourierProperCommonOpen_reflection (n : ℕ) (s : Kˣ) :
    (specIso (overlapReflection n (s : K) s.ne_zero)).hom ≫
        originalFourierProperNativeCommonOpenInclusion n (s : K) s.ne_zero =
      originalFourierProperNativeCommonOpenInclusion n (s : K) s.ne_zero ≫
        (globalReflectionIso n (s : K) s.ne_zero).hom := by
  have hc : toAffine n (s : K) ≫
      (specIso (quadraticLocalCurveReflection n (s : K))).hom =
    (specIso (overlapReflection n (s : K) s.ne_zero)).hom ≫ toAffine n (s : K) :=
    specIso_compatible (affineToOverlapAlg n (s : K))
      (quadraticLocalCurveReflection n (s : K)) (overlapReflection n (s : K) s.ne_zero)
      (overlapReflection_affine n (s : K) s.ne_zero)
  unfold originalFourierProperNativeCommonOpenInclusion
  calc
    _ = ((specIso (overlapReflection n (s : K) s.ne_zero)).hom ≫ toAffine n (s : K)) ≫
        affineInclusion n (s : K) s.ne_zero := (Category.assoc _ _ _).symm
    _ = (toAffine n (s : K) ≫ (specIso (quadraticLocalCurveReflection n (s : K))).hom) ≫
        affineInclusion n (s : K) s.ne_zero :=
      congrArg (fun f => f ≫ affineInclusion n (s : K) s.ne_zero) hc.symm
    _ = toAffine n (s : K) ≫ ((specIso (quadraticLocalCurveReflection n (s : K))).hom ≫
        affineInclusion n (s : K) s.ne_zero) := Category.assoc _ _ _
    _ = toAffine n (s : K) ≫ (affineInclusion n (s : K) s.ne_zero ≫
        (globalReflectionIso n (s : K) s.ne_zero).hom) :=
      congrArg (fun f => toAffine n (s : K) ≫ f)
        (globalReflectionIso_affine n (s : K) s.ne_zero).symm
    _ = _ := (Category.assoc _ _ _).symm

end Ree.InfinityChart
