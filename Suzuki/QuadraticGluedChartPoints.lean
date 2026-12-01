/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticCurveGluing
import Suzuki.QuadraticChartPoints

/-! Scheme morphisms into the glued residue curve specified by chart points,
their compatibility with the structure map, and their agreement on the
principal overlap.

The chart inclusions are restated with affine spectra as their sources so
that every composition below is a composition of `Spec.map`s; the named
scheme abbreviations `quadraticASCurve`, `quadraticInfinityCurve` and
`quadraticCurveOverlap` are definitionally these spectra but do not unfold
at the transparency used by `rw`.
-/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {K R S : Type u} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

noncomputable def quadraticAffineChartInclusion (n : ℕ) :
    Spec (CommRingCat.of (ASAlgebra (quadraticASPolynomial (K := K) n))) ⟶
      quadraticGluedCurve (K := K) n :=
  quadraticGluedAffineInclusion (K := K) n

noncomputable def quadraticInfinityChartInclusion (n : ℕ) :
    Spec (CommRingCat.of (QuadraticInfinityAlgebra K n)) ⟶ quadraticGluedCurve (K := K) n :=
  quadraticGluedInfinityInclusion (K := K) n

theorem quadraticAffineChartInclusion_over (n : ℕ) :
    quadraticAffineChartInclusion (K := K) n ≫ quadraticGluedCurveStructureMap (K := K) n =
      Spec.map (CommRingCat.ofHom
        (algebraMap K (ASAlgebra (quadraticASPolynomial (K := K) n)))) :=
  quadraticGluedAffineInclusion_over (K := K) n

theorem quadraticInfinityChartInclusion_over (n : ℕ) :
    quadraticInfinityChartInclusion (K := K) n ≫ quadraticGluedCurveStructureMap (K := K) n =
      Spec.map (CommRingCat.ofHom (algebraMap K (QuadraticInfinityAlgebra K n))) :=
  quadraticGluedInfinityInclusion_over (K := K) n

noncomputable def quadraticGluedASPoint (n : ℕ)
    (f : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] R) :
    Spec (CommRingCat.of R) ⟶ quadraticGluedCurve (K := K) n :=
  Spec.map (CommRingCat.ofHom f.toRingHom) ≫ quadraticAffineChartInclusion (K := K) n

noncomputable def quadraticGluedInfinityChartPoint (n : ℕ)
    (f : QuadraticInfinityAlgebra K n →ₐ[K] R) :
    Spec (CommRingCat.of R) ⟶ quadraticGluedCurve (K := K) n :=
  Spec.map (CommRingCat.ofHom f.toRingHom) ≫ quadraticInfinityChartInclusion (K := K) n

theorem quadraticGluedASPoint_over (n : ℕ)
    (f : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] R) :
    quadraticGluedASPoint n f ≫ quadraticGluedCurveStructureMap (K := K) n =
      Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  rw [quadraticGluedASPoint, Category.assoc, quadraticAffineChartInclusion_over, ← Spec.map_comp]
  exact congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of R => Spec.map g)
    (congrArg CommRingCat.ofHom (RingHom.ext fun x => f.commutes x))

theorem quadraticGluedInfinityChartPoint_over (n : ℕ)
    (f : QuadraticInfinityAlgebra K n →ₐ[K] R) :
    quadraticGluedInfinityChartPoint n f ≫ quadraticGluedCurveStructureMap (K := K) n =
      Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  rw [quadraticGluedInfinityChartPoint, Category.assoc, quadraticInfinityChartInclusion_over,
    ← Spec.map_comp]
  exact congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of R => Spec.map g)
    (congrArg CommRingCat.ofHom (RingHom.ext fun x => f.commutes x))

theorem quadraticGluedASPoint_comp (n : ℕ)
    (f : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] R) (g : R →ₐ[K] S) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ quadraticGluedASPoint n f =
      quadraticGluedASPoint n (g.comp f) := by
  rw [quadraticGluedASPoint, quadraticGluedASPoint, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem quadraticGluedInfinityChartPoint_comp (n : ℕ)
    (f : QuadraticInfinityAlgebra K n →ₐ[K] R) (g : R →ₐ[K] S) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ quadraticGluedInfinityChartPoint n f =
      quadraticGluedInfinityChartPoint n (g.comp f) := by
  rw [quadraticGluedInfinityChartPoint, quadraticGluedInfinityChartPoint, ← Category.assoc,
    ← Spec.map_comp]
  rfl

theorem quadraticCurveOverlapToInfinity_eq_specMap (n : ℕ) :
    quadraticCurveOverlapToInfinity (K := K) n =
      Spec.map (CommRingCat.ofHom (quadraticInfinityToAffineOverlap (K := K) n).toRingHom) := by
  have hcomp : CommRingCat.ofHom
        (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityOverlap K n)) ≫
      CommRingCat.ofHom (quadraticOverlapEquiv (K := K) n).symm.toRingHom =
      CommRingCat.ofHom (quadraticInfinityToAffineOverlap (K := K) n).toRingHom :=
    congrArg CommRingCat.ofHom (RingHom.ext fun x => quadraticOverlapBackward_base n x)
  exact (Spec.map_comp _ _).symm.trans
    (congrArg (fun g : CommRingCat.of (QuadraticInfinityAlgebra K n) ⟶
        CommRingCat.of (QuadraticAffineOverlap K n) => Spec.map g) hcomp)

theorem quadraticChart_glue_condition (n : ℕ) :
    Spec.map (CommRingCat.ofHom (algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n))
        (QuadraticAffineOverlap K n))) ≫ quadraticAffineChartInclusion (K := K) n =
      Spec.map (CommRingCat.ofHom (quadraticInfinityToAffineOverlap (K := K) n).toRingHom) ≫
        quadraticInfinityChartInclusion (K := K) n :=
  (quadraticGluedCurve_glue_condition (K := K) n).trans
    (congrArg (fun j => j ≫ quadraticGluedInfinityInclusion (K := K) n)
      (quadraticCurveOverlapToInfinity_eq_specMap (K := K) n))

theorem quadraticGluedChartPoint_overlap (n : ℕ) (f : QuadraticAffineOverlap K n →ₐ[K] R) :
    quadraticGluedASPoint n (f.comp (IsScalarTower.toAlgHom K
      (ASAlgebra (quadraticASPolynomial (K := K) n)) (QuadraticAffineOverlap K n))) =
    quadraticGluedInfinityChartPoint n (f.comp (quadraticInfinityToAffineOverlap n)) := by
  have hA : Spec.map (CommRingCat.ofHom (f.comp (IsScalarTower.toAlgHom K
        (ASAlgebra (quadraticASPolynomial (K := K) n))
        (QuadraticAffineOverlap K n))).toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n))
          (QuadraticAffineOverlap K n))) :=
    Spec.map_comp (CommRingCat.ofHom (algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n))
      (QuadraticAffineOverlap K n))) (CommRingCat.ofHom f.toRingHom)
  have hB : Spec.map (CommRingCat.ofHom
        (f.comp (quadraticInfinityToAffineOverlap (K := K) n)).toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (quadraticInfinityToAffineOverlap (K := K) n).toRingHom) :=
    Spec.map_comp (CommRingCat.ofHom (quadraticInfinityToAffineOverlap (K := K) n).toRingHom)
      (CommRingCat.ofHom f.toRingHom)
  rw [quadraticGluedASPoint, quadraticGluedInfinityChartPoint, hA, hB, Category.assoc,
    Category.assoc, quadraticChart_glue_condition]

end Suzuki
