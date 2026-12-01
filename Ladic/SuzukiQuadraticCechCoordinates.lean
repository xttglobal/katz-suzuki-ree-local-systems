/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticMayerVietoris
import Ladic.OpenAffineChartSections

/-! Coordinates of the structural restriction maps in the two-chart
Mayer–Vietoris square. -/

noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
variable {K : Type} [Field K] (n : ℕ)

def quadraticCoherentAffineToOverlap :
    ASAlgebra (quadraticASPolynomial (K := K) n) →+* QuadraticAffineOverlap K n :=
  algebraMap _ _

def quadraticCoherentInfinityToOverlap :
    QuadraticInfinityAlgebra K n →+* QuadraticAffineOverlap K n :=
  (quadraticOverlapEquiv (K := K) n).symm.toRingHom.comp (algebraMap _ _)

theorem quadraticCoherentInfinityToOverlap_spec :
    quadraticCurveOverlapToInfinity (K := K) n =
      Spec.map (CommRingCat.ofHom (quadraticCoherentInfinityToOverlap (K := K) n)) := by
  change Spec.map (CommRingCat.ofHom (quadraticOverlapEquiv (K := K) n).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap _ _)) = _
  rw [← Spec.map_comp]
  rfl

theorem quadraticCoherentAffineSectionsIso_restrict :
    (quadraticGluedCurve (K := K) n).presheaf.map (quadraticCoherentMayerVietorisSquare (K := K) n).f₁₂.op ≫
        (quadraticCoherentOverlapSectionsIso (K := K) n).hom =
      (quadraticCoherentAffineSectionsIso (K := K) n).hom ≫
        CommRingCat.ofHom (quadraticCoherentAffineToOverlap (K := K) n) := by
  exact @openAffineChartSectionsIso_restrict_of_map
    (.of (ASAlgebra (quadraticASPolynomial (K := K) n))) (.of (QuadraticAffineOverlap K n)) (quadraticGluedCurve (K := K) n)
    (quadraticGluedAffineInclusion (K := K) n) (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToAffine (K := K) n ≫ quadraticGluedAffineInclusion (K := K) n)
    (CommRingCat.ofHom (quadraticCoherentAffineToOverlap (K := K) n))
    (quadraticGluedAffineInclusion_isOpenImmersion (K := K) n) (quadraticCurveOverlapToAffine_isOpenImmersion (K := K) n)
    (inferInstanceAs (IsOpenImmersion (quadraticCurveOverlapToAffine (K := K) n ≫ quadraticGluedAffineInclusion (K := K) n))) rfl rfl
    (quadraticCoherentMayerVietorisSquare (K := K) n).f₁₂

theorem quadraticCoherentInfinitySectionsIso_restrict :
    (quadraticGluedCurve (K := K) n).presheaf.map (quadraticCoherentMayerVietorisSquare (K := K) n).f₁₃.op ≫
        (quadraticCoherentOverlapSectionsIso (K := K) n).hom =
      (quadraticCoherentInfinitySectionsIso (K := K) n).hom ≫
        CommRingCat.ofHom (quadraticCoherentInfinityToOverlap (K := K) n) := by
  exact @openAffineChartSectionsIso_restrict_of_map
    (.of (QuadraticInfinityAlgebra K n)) (.of (QuadraticAffineOverlap K n)) (quadraticGluedCurve (K := K) n)
    (quadraticGluedInfinityInclusion (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n) (quadraticCurveOverlapToAffine (K := K) n ≫ quadraticGluedAffineInclusion (K := K) n)
    (CommRingCat.ofHom (quadraticCoherentInfinityToOverlap (K := K) n))
    (quadraticGluedInfinityInclusion_isOpenImmersion (K := K) n) (quadraticCurveOverlapToInfinity_isOpenImmersion (K := K) n)
    (inferInstanceAs (IsOpenImmersion (quadraticCurveOverlapToAffine (K := K) n ≫ quadraticGluedAffineInclusion (K := K) n)))
    (quadraticCoherentInfinityToOverlap_spec (K := K) n)
    (pushout.condition (f := quadraticCurveOverlapToAffine (K := K) n) (g := quadraticCurveOverlapToInfinity (K := K) n)).symm
    (quadraticCoherentMayerVietorisSquare (K := K) n).f₁₃

def quadraticCoherentAffineZeroEquiv :
    (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} 0
      (quadraticCoherentAffineOpen (K := K) n) ≃+ ASAlgebra (quadraticASPolynomial (K := K) n) :=
  (sheafCohomologyRepresentableZeroEquiv _ _ _).trans
    (quadraticCoherentAffineSectionsIso (K := K) n).commRingCatIsoToRingEquiv.toAddEquiv

def quadraticCoherentInfinityZeroEquiv :
    (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} 0
      (quadraticCoherentInfinityOpen (K := K) n) ≃+ QuadraticInfinityAlgebra K n :=
  (sheafCohomologyRepresentableZeroEquiv _ _ _).trans
    (quadraticCoherentInfinitySectionsIso (K := K) n).commRingCatIsoToRingEquiv.toAddEquiv

theorem quadraticCoherentZero_restrict_affine
    (x : (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} 0
      (quadraticCoherentAffineOpen (K := K) n)) :
    quadraticCoherentOverlapZeroEquiv (K := K) n
        (((structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).cohomologyPresheaf 0).map
          (quadraticCoherentMayerVietorisSquare (K := K) n).f₁₂.op x) =
      quadraticCoherentAffineToOverlap (K := K) n (quadraticCoherentAffineZeroEquiv (K := K) n x) := by
  exact (congrArg (quadraticCoherentOverlapSectionsIso (K := K) n).hom
    (sheafCohomologyRepresentableZeroEquiv_restrict _ _ _ x)).trans
      (ConcreteCategory.congr_hom (quadraticCoherentAffineSectionsIso_restrict (K := K) n)
        (sheafCohomologyRepresentableZeroEquiv _ _ _ x))

theorem quadraticCoherentZero_restrict_infinity
    (x : (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} 0
      (quadraticCoherentInfinityOpen (K := K) n)) :
    quadraticCoherentOverlapZeroEquiv (K := K) n
        (((structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).cohomologyPresheaf 0).map
          (quadraticCoherentMayerVietorisSquare (K := K) n).f₁₃.op x) =
      quadraticCoherentInfinityToOverlap (K := K) n (quadraticCoherentInfinityZeroEquiv (K := K) n x) := by
  exact (congrArg (quadraticCoherentOverlapSectionsIso (K := K) n).hom
    (sheafCohomologyRepresentableZeroEquiv_restrict _ _ _ x)).trans
      (ConcreteCategory.congr_hom (quadraticCoherentInfinitySectionsIso_restrict (K := K) n)
        (sheafCohomologyRepresentableZeroEquiv _ _ _ x))

end Suzuki
