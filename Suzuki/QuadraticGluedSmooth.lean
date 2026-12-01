/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinitySmooth
import Suzuki.QuadraticCurveGluing
import Suzuki.QuadraticASScheme
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Row 10 and row 14: the glued residue curve is smooth over the constant
field. Both charts are smooth affine algebras and smoothness is local on the
source. -/

namespace Suzuki

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [CharP K 2]

theorem quadraticInfinityCurve_smooth (n : ℕ) (hn : 1 ≤ n) :
    AlgebraicGeometry.Smooth (quadraticInfinityCurveStructureMap (K := K) n) := by
  haveI := quadraticInfinityAlgebra_smooth (K := K) n hn
  change AlgebraicGeometry.Smooth
    (Spec.map (CommRingCat.ofHom (algebraMap K (QuadraticInfinityAlgebra K n))))
  rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

theorem quadraticGluedCurveStructureMap_smooth (n : ℕ) (hn : 1 ≤ n) :
    AlgebraicGeometry.Smooth (quadraticGluedCurveStructureMap (K := K) n) := by
  let F := span (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n)
  let 𝒰 := Scheme.IsLocallyDirected.openCover F
  haveI := quadraticASCurve_smooth (K := K) n
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.Smooth) 𝒰).mpr
  intro i
  change WalkingSpan at i
  simp only [𝒰, Scheme.IsLocallyDirected.openCover_f]
  cases i with
  | none =>
      rw [← colimit.w F WalkingSpan.Hom.fst]
      change AlgebraicGeometry.Smooth ((quadraticCurveOverlapToAffine (K := K) n ≫
        quadraticGluedAffineInclusion (K := K) n) ≫ quadraticGluedCurveStructureMap (K := K) n)
      rw [Category.assoc, quadraticGluedAffineInclusion_over]
      infer_instance
  | some i =>
      cases i with
      | left =>
          change AlgebraicGeometry.Smooth (quadraticGluedAffineInclusion (K := K) n ≫
            quadraticGluedCurveStructureMap (K := K) n)
          rw [quadraticGluedAffineInclusion_over]
          infer_instance
      | right =>
          change AlgebraicGeometry.Smooth (quadraticGluedInfinityInclusion (K := K) n ≫
            quadraticGluedCurveStructureMap (K := K) n)
          rw [quadraticGluedInfinityInclusion_over]
          exact quadraticInfinityCurve_smooth n hn

end Suzuki
