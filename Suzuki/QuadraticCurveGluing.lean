/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticOverlapEquiv
import Suzuki.QuadraticASScheme
import Mathlib.AlgebraicGeometry.Limits

/-! The affine residue curve and its infinity chart are glued along their
explicit principal-open isomorphism. This constructs a scheme with the
two charts and a structure map to the constant field.
-/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

noncomputable def quadraticInfinityCurve (n : ℕ) : Scheme :=
  Spec (CommRingCat.of (QuadraticInfinityAlgebra K n))

noncomputable def quadraticCurveOverlap (n : ℕ) : Scheme :=
  Spec (CommRingCat.of (QuadraticAffineOverlap K n))

noncomputable def quadraticCurveOverlapToAffine (n : ℕ) :
    quadraticCurveOverlap (K := K) n ⟶ quadraticASCurve (K := K) n :=
  Spec.map (CommRingCat.ofHom (algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n)) (QuadraticAffineOverlap K n)))

noncomputable def quadraticCurveOverlapToInfinity (n : ℕ) :
    quadraticCurveOverlap (K := K) n ⟶ quadraticInfinityCurve (K := K) n :=
  (affineAlgebraIso (quadraticOverlapEquiv (K := K) n)).hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityOverlap K n)))

instance quadraticCurveOverlapToAffine_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (quadraticCurveOverlapToAffine (K := K) n) := by
  exact Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of (ASAlgebra (quadraticASPolynomial (K := K) n))) (quadraticASU (K := K) n)

instance quadraticCurveOverlapToInfinity_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (quadraticCurveOverlapToInfinity (K := K) n) := by
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityOverlap K n)))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of (QuadraticInfinityAlgebra K n)) (quadraticInfinityZ (K := K) n)
  exact IsOpenImmersion.comp (affineAlgebraIso (quadraticOverlapEquiv (K := K) n)).hom
    (Spec.map (CommRingCat.ofHom (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityOverlap K n))))

noncomputable def quadraticGluedCurve (n : ℕ) : Scheme :=
  pushout (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n)

noncomputable def quadraticGluedAffineInclusion (n : ℕ) :
    quadraticASCurve (K := K) n ⟶ quadraticGluedCurve (K := K) n :=
  pushout.inl _ _

noncomputable def quadraticGluedInfinityInclusion (n : ℕ) :
    quadraticInfinityCurve (K := K) n ⟶ quadraticGluedCurve (K := K) n :=
  pushout.inr _ _

instance quadraticGluedAffineInclusion_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (quadraticGluedAffineInclusion (K := K) n) := by
  change IsOpenImmersion (colimit.ι (span (quadraticCurveOverlapToAffine (K := K) n)
    (quadraticCurveOverlapToInfinity (K := K) n)) WalkingSpan.left)
  infer_instance

instance quadraticGluedInfinityInclusion_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (quadraticGluedInfinityInclusion (K := K) n) := by
  change IsOpenImmersion (colimit.ι (span (quadraticCurveOverlapToAffine (K := K) n)
    (quadraticCurveOverlapToInfinity (K := K) n)) WalkingSpan.right)
  infer_instance

theorem quadraticGluedCurve_glue_condition (n : ℕ) :
    quadraticCurveOverlapToAffine (K := K) n ≫ quadraticGluedAffineInclusion (K := K) n =
      quadraticCurveOverlapToInfinity (K := K) n ≫ quadraticGluedInfinityInclusion (K := K) n :=
  pushout.condition

noncomputable def quadraticInfinityCurveStructureMap (n : ℕ) :
    quadraticInfinityCurve (K := K) n ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (QuadraticInfinityAlgebra K n)))

theorem quadraticCurveOverlap_structure_compatible (n : ℕ) :
    quadraticCurveOverlapToAffine (K := K) n ≫ quadraticASCurveStructureMap (K := K) n =
      quadraticCurveOverlapToInfinity (K := K) n ≫ quadraticInfinityCurveStructureMap (K := K) n := by
  change Spec.map (CommRingCat.ofHom (algebraMap _ (QuadraticAffineOverlap K n))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K _)) =
      (affineAlgebraIso (quadraticOverlapEquiv (K := K) n)).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap _ (QuadraticInfinityOverlap K n))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K _))
  rw [← Spec.map_comp, ← Spec.map_comp]
  have ha : (CommRingCat.ofHom (algebraMap K (ASAlgebra (quadraticASPolynomial (K := K) n)))) ≫
      CommRingCat.ofHom (algebraMap _ (QuadraticAffineOverlap K n)) =
      CommRingCat.ofHom (algebraMap K (QuadraticAffineOverlap K n)) := by
    ext x
    exact (IsScalarTower.algebraMap_apply K _ _ x).symm
  have hb : (CommRingCat.ofHom (algebraMap K (QuadraticInfinityAlgebra K n))) ≫
      CommRingCat.ofHom (algebraMap _ (QuadraticInfinityOverlap K n)) =
      CommRingCat.ofHom (algebraMap K (QuadraticInfinityOverlap K n)) := by
    ext x
    exact (IsScalarTower.algebraMap_apply K _ _ x).symm
  rw [ha, hb, affineAlgebraIso_over]

noncomputable def quadraticGluedCurveStructureMap (n : ℕ) :
    quadraticGluedCurve (K := K) n ⟶ Spec (CommRingCat.of K) :=
  pushout.desc (quadraticASCurveStructureMap (K := K) n) (quadraticInfinityCurveStructureMap (K := K) n)
    (quadraticCurveOverlap_structure_compatible (K := K) n)

theorem quadraticGluedAffineInclusion_over (n : ℕ) :
    quadraticGluedAffineInclusion (K := K) n ≫ quadraticGluedCurveStructureMap (K := K) n = quadraticASCurveStructureMap (K := K) n :=
  pushout.inl_desc _ _ _

theorem quadraticGluedInfinityInclusion_over (n : ℕ) :
    quadraticGluedInfinityInclusion (K := K) n ≫ quadraticGluedCurveStructureMap (K := K) n = quadraticInfinityCurveStructureMap (K := K) n :=
  pushout.inr_desc _ _ _

end Suzuki
