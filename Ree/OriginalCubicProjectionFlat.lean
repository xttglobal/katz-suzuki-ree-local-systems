/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeCurveProper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Flatness of the original cubic projection from its Cartesian
affine/infinity cover. Both coordinate algebras are already free of rank
three. -/
@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial CategoryTheory AlgebraicGeometry Ladic
variable {K : Type} [Field K] [CharP K 3]

instance originalCubicInfinityProjection_flat (n : ℕ) (s : K) : Flat (projection n s) := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n s))))
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

instance originalCubicAffineProjection_flat (n : ℕ) (s : K) :
    Flat (quadraticLocalCurveProjection n s) := by
  letI : Etale (quadraticLocalCurveProjection n s) :=
    (quadraticLocalCurve_finite_etale n s).2
  infer_instance

instance originalCubicProjection_flat (n : ℕ) (s : K) (hs : s ≠ 0) :
    Flat (cubicMap n s hs) :=
  property_of_binary_pullbacks (@Flat) RationalBase.affine RationalBase.infinity
    RationalBase.covered (cubicMap n s hs) (affineInclusion n s hs) (infinityInclusion n s hs)
    (quadraticLocalCurveProjection n s) (projection n s)
    (cubicMap_affine_cartesian n s hs) (cubicMap_infinity_cartesian n s hs)
    (originalCubicAffineProjection_flat n s) (originalCubicInfinityProjection_flat n s)

end Ree.InfinityChart
