/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticGluedIntegral
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! The glued curve is quasi-compact and its structure morphism is locally
of finite type. These finite-type properties do not assert properness.
-/

namespace Suzuki

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

theorem quadraticASCurveStructureMap_locallyOfFiniteType (n : ℕ) :
    LocallyOfFiniteType (quadraticASCurveStructureMap (K := K) n) := by
  haveI : Algebra.FiniteType K (ASAlgebra (quadraticASPolynomial (K := K) n)) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K K[X]) inferInstance
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
    (algebraMap K (ASAlgebra (quadraticASPolynomial (K := K) n)))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem quadraticInfinityCurveStructureMap_locallyOfFiniteType (n : ℕ) :
    LocallyOfFiniteType (quadraticInfinityCurveStructureMap (K := K) n) := by
  haveI : Algebra.FiniteType K (QuadraticInfinityAlgebra K n) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K K[X]) inferInstance
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (QuadraticInfinityAlgebra K n))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem quadraticGluedCurveStructureMap_locallyOfFiniteType (n : ℕ) :
    LocallyOfFiniteType (quadraticGluedCurveStructureMap (K := K) n) := by
  let F := span (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n)
  let 𝒰 := Scheme.IsLocallyDirected.openCover F
  haveI := quadraticASCurveStructureMap_locallyOfFiniteType (K := K) n
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) 𝒰).mpr
  intro i
  change WalkingSpan at i
  simp only [𝒰, Scheme.IsLocallyDirected.openCover_f]
  cases i with
  | none =>
      rw [← colimit.w F WalkingSpan.Hom.fst]
      change LocallyOfFiniteType ((quadraticCurveOverlapToAffine (K := K) n ≫
        quadraticGluedAffineInclusion (K := K) n) ≫ quadraticGluedCurveStructureMap (K := K) n)
      rw [Category.assoc, quadraticGluedAffineInclusion_over]
      infer_instance
  | some i =>
      cases i with
      | left =>
          change LocallyOfFiniteType (quadraticGluedAffineInclusion (K := K) n ≫ quadraticGluedCurveStructureMap (K := K) n)
          rw [quadraticGluedAffineInclusion_over]
          infer_instance
      | right =>
          change LocallyOfFiniteType (quadraticGluedInfinityInclusion (K := K) n ≫ quadraticGluedCurveStructureMap (K := K) n)
          rw [quadraticGluedInfinityInclusion_over]
          exact quadraticInfinityCurveStructureMap_locallyOfFiniteType n

theorem quadraticGluedCurve_compactSpace (n : ℕ) : CompactSpace (quadraticGluedCurve (K := K) n) := by
  let F := span (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n)
  let 𝒰 := Scheme.IsLocallyDirected.openCover F
  haveI : Finite 𝒰.I₀ := by change Finite WalkingSpan; infer_instance
  haveI (i : 𝒰.I₀) : CompactSpace (𝒰.X i) := by
    change WalkingSpan at i
    dsimp only [𝒰]
    change CompactSpace (F.obj i)
    cases i with
    | none => change CompactSpace (Spec (CommRingCat.of (QuadraticAffineOverlap K n))); infer_instance
    | some i =>
        cases i with
        | left => change CompactSpace (Spec (CommRingCat.of (ASAlgebra (quadraticASPolynomial (K := K) n)))); infer_instance
        | right => change CompactSpace (Spec (CommRingCat.of (QuadraticInfinityAlgebra K n))); infer_instance
  exact 𝒰.compactSpace

theorem quadraticGluedCurveStructureMap_quasiCompact (n : ℕ) :
    QuasiCompact (quadraticGluedCurveStructureMap (K := K) n) := by
  haveI := quadraticGluedCurve_compactSpace (K := K) n
  infer_instance

end Suzuki
