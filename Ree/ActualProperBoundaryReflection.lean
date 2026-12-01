/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ReeCurveDeckAction
import Ree.ReeCurveProper
import Ladic.PolynomialFiniteZeroFiber
import Ladic.NativeAffineFiniteQuotientClosedExtension
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The original affine zero fiber and reduced infinity origin are closed
boundary schemes of the original proper joint cubic curve. Their
inclusions are fixed by the global reflection. This does not identify a
coefficient boundary functor or replace compact support by ordinary
cohomology. -/

noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Polynomial Ladic
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def properAffineZeroIdeal (n : ℕ) (s : K) :
    Ideal (QuadraticLocalCurveAlgebra n s) :=
  Ideal.span {quadraticLocalCurveX n s}

abbrev ProperAffineZeroAlgebra (n : ℕ) (s : K) :=
  QuadraticLocalCurveAlgebra n s ⧸ properAffineZeroIdeal n s

theorem properAffineZeroVariable (n : ℕ) (s : K) :
    Ideal.Quotient.mkₐ K (properAffineZeroIdeal n s)
      (quadraticLocalCurveX n s) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

instance properAffineZeroAlgebra_finite (n : ℕ) (s : K) :
    Module.Finite K (ProperAffineZeroAlgebra n s) := by
  letI : Module.Finite K[X] (ProperAffineZeroAlgebra n s) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ K[X] (properAffineZeroIdeal n s)).toLinearMap
      (Ideal.Quotient.mkₐ_surjective K[X] (properAffineZeroIdeal n s))
  apply polynomialFiniteOfZeroVariable (K := K) (A := ProperAffineZeroAlgebra n s)
  exact properAffineZeroVariable n s

def properAffineZeroInclusion (n : ℕ) (s : K) (hs : s ≠ 0) :
    Spec (.of (ProperAffineZeroAlgebra n s)) ⟶ gluedCurve n s hs :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (properAffineZeroIdeal n s))) ≫
    affineInclusion n s hs

theorem properAffineZeroInclusion_reflection (n : ℕ) (s : K) (hs : s ≠ 0) :
    properAffineZeroInclusion n s hs ≫ (globalReflectionIso n s hs).hom =
      properAffineZeroInclusion n s hs :=
  (globalReflection_affine_fixed_iff n s hs
    (Ideal.Quotient.mkₐ K (properAffineZeroIdeal n s))).mpr
      (properAffineZeroVariable n s)

instance properAffineZeroInclusion_isClosedImmersion
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsClosedImmersion (properAffineZeroInclusion n s hs) := by
  letI := (chartInclusions_open n s hs).1
  have hst : affineInclusion n s hs ≫ gluedStructure n s hs =
      Spec.map (CommRingCat.ofHom
        (algebraMap K (QuadraticLocalCurveAlgebra n s))) := by
    rw [affineInclusion_structure]
    change Spec.map (CommRingCat.ofHom
        (algebraMap K[X] (QuadraticLocalCurveAlgebra n s))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K K[X])) = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (IsScalarTower.algebraMap_eq K K[X]
      (QuadraticLocalCurveAlgebra n s)).symm
  exact nativeAffineFiniteQuotientInclusion_isClosedImmersion
    (affineInclusion n s hs) (gluedStructure n s hs)
    hst (properAffineZeroIdeal n s)

def properInfinityOriginInclusion (n : ℕ) (s : K) (hs : s ≠ 0) :
    Spec (.of K) ⟶ gluedCurve n s hs :=
  Spec.map (CommRingCat.ofHom (infinityOrigin n s).toRingHom) ≫
    infinityInclusion n s hs

theorem properInfinityOriginInclusion_reflection
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    properInfinityOriginInclusion n s hs ≫ (globalReflectionIso n s hs).hom =
      properInfinityOriginInclusion n s hs := by
  apply (globalReflection_infinity_fixed_iff n s hs (infinityOrigin n s)).mpr
  exact ⟨infinityOrigin_U n s, infinityOrigin_V n s⟩

end Ree.InfinityChart
