/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperNativePicardFrames
import Ladic.ActualSpecAffineUnitSheafNormDiagram
import Ladic.NativeSchemeChartUnitNormRefinement
import Ladic.NativeBinaryOpenSheafHomGluing
import Ree.OriginalProperCubicNormOverlapGeometry
import Mathlib.RingTheory.Localization.NormTrace

/- The global norm on the proper Gaussian double cover and its Picard
map. Both local determinant norms are constructed; full overlap
compatibility, glues them. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Ree.InfinityChart
open scoped LaurentPolynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local instance gaussianNormHasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) Ab.{0}) :=
  IsGrothendieckAbelian.hasExt _
variable {K : Type} [Field K] [CharP K 3]

theorem affineNorm_overlap (z : AffineAlgebra K) :
    Algebra.norm K[T;T⁻¹] (affineOverlapMap (K := K) z) =
      oppositeCoordinate (Algebra.norm K[X] z) := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : Algebra (AffineAlgebra K) (OverlapAlgebra K) :=
    (affineOverlapMap (K := K)).toAlgebra
  letI : Algebra K[X] (OverlapAlgebra K) :=
    ((algebraMap K[T;T⁻¹] (OverlapAlgebra K)).comp oppositeCoordinate).toAlgebra
  letI : Module K[X] (OverlapAlgebra K) := Algebra.toModule
  letI : SMul K[X] (OverlapAlgebra K) := Algebra.toSMul
  letI : SMul K[T;T⁻¹] (OverlapAlgebra K) := Algebra.toSMul
  letI : IsScalarTower K[X] K[T;T⁻¹] (OverlapAlgebra K) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (AffineAlgebra K) (OverlapAlgebra K) :=
    IsScalarTower.of_algebraMap_eq' (affineOverlapMap_base (K := K)).symm
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := oppositeCoordinate_localization
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (AffineAlgebra K) (Submonoid.powers (X : K[X])))
      (OverlapAlgebra K) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using affineOverlapMap_localization (K := K)
  exact Algebra.norm_localization K[X] (Submonoid.powers (X : K[X])) z

theorem infinityNorm_overlap (z : InfinityAlgebra K) :
    Algebra.norm K[T;T⁻¹] (infinityOverlapMap (K := K) z) =
      laurentCoordinate (Algebra.norm K[X] z) := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : Algebra K[X] (OverlapAlgebra K) :=
    ((algebraMap K[T;T⁻¹] (OverlapAlgebra K)).comp laurentCoordinate).toAlgebra
  letI : Module K[X] (OverlapAlgebra K) := Algebra.toModule
  letI : SMul K[X] (OverlapAlgebra K) := Algebra.toSMul
  letI : SMul K[T;T⁻¹] (OverlapAlgebra K) := Algebra.toSMul
  letI : IsScalarTower K[X] K[T;T⁻¹] (OverlapAlgebra K) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (InfinityAlgebra K) (OverlapAlgebra K) :=
    IsScalarTower.of_algebraMap_eq' (infinityOverlapMap_base (K := K)).symm
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := laurentCoordinate_localization
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (InfinityAlgebra K) (Submonoid.powers (X : K[X])))
      (OverlapAlgebra K) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using infinityOverlapMap_localization (K := K)
  exact Algebra.norm_localization K[X] (Submonoid.powers (X : K[X])) z

def affineUnitSheafNorm := actualFiniteFreeAffineUnitSheafNorm K[X] (AffineAlgebra K)
def infinityUnitSheafNorm := actualFiniteFreeAffineUnitSheafNorm K[X] (InfinityAlgebra K)

def overlapUnitSheafNorm :=
  actualFiniteFreeAffineUnitSheafNorm K[T;T⁻¹] (OverlapAlgebra K)

theorem affineUnitSheafNorm_overlap :
    affineUnitSheafNorm (K := K) ≫
        nativeSchemeOpenChartUnitCoefficient RationalBase.negative =
      nativeSchemeOpenChartUnitNormForward RationalBase.negative
        (actualFiniteFreeAffineProjection K[X] (AffineAlgebra K))
        (actualFiniteFreeAffineProjection K[T;T⁻¹] (OverlapAlgebra K))
        (toAffine (K := K))
        (actualSpecNormProjectionSquare oppositeCoordinate (affineOverlapMap (K := K))
          (affineOverlapMap_base (K := K)))
        (overlapUnitSheafNorm (K := K)) :=
  actualSpecAffineUnitSheafNormDiagram oppositeCoordinate (affineOverlapMap (K := K))
    (affineOverlapMap_base (K := K)) (affineNorm_overlap (K := K))

theorem infinityUnitSheafNorm_overlap :
    infinityUnitSheafNorm (K := K) ≫
        nativeSchemeOpenChartUnitCoefficient RationalBase.positive =
      nativeSchemeOpenChartUnitNormForward RationalBase.positive
        (actualFiniteFreeAffineProjection K[X] (InfinityAlgebra K))
        (actualFiniteFreeAffineProjection K[T;T⁻¹] (OverlapAlgebra K))
        (toInfinity (K := K))
        (actualSpecNormProjectionSquare laurentCoordinate (infinityOverlapMap (K := K))
          (infinityOverlapMap_base (K := K)))
        (overlapUnitSheafNorm (K := K)) :=
  actualSpecAffineUnitSheafNormDiagram laurentCoordinate (infinityOverlapMap (K := K))
    (infinityOverlapMap_base (K := K)) (infinityNorm_overlap (K := K))

def affineChartUnitNormRestriction :=
  nativeSchemeOpenChartUnitNormRestriction RationalBase.affine
    (projection (K := K)) affineProjection affineInclusion affineInclusion_projection
    (affineUnitSheafNorm (K := K))

def infinityChartUnitNormRestriction :=
  nativeSchemeOpenChartUnitNormRestriction RationalBase.infinity
    (projection (K := K)) infinityProjection infinityInclusion infinityInclusion_projection
    (infinityUnitSheafNorm (K := K))

private theorem chartUnitNormRestriction_congr
    {X Y A B : Scheme} (p : X ⟶ Y) (q : A ⟶ B)
    (b c : A ⟶ X) (i j : B ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : b ≫ p = q ≫ i) (t : c ≫ p = q ≫ j)
    (N : nativeSchemeUnitPushforward q ⟶ ringUnitsSheaf B.sheaf)
    (hb : b = c) (hi : i = j) (W : Y.Opens)
    (hW : W ≤ i.opensRange) (hV : W ≤ j.opensRange) :
    (nativeSchemeOpenChartUnitNormRestriction i p q b h N).app (op ⟨W, hW⟩) =
      (nativeSchemeOpenChartUnitNormRestriction j p q c t N).app (op ⟨W, hV⟩) := by
  subst c
  subst j
  rfl

theorem chartUnitNorm_compatible
    (W : (RationalBase.base (K := K)).Opens)
    (hW : W ≤ RationalBase.affine.opensRange)
    (hV : W ≤ RationalBase.infinity.opensRange) :
    (affineChartUnitNormRestriction (K := K)).app (op ⟨W, hW⟩) =
      (infinityChartUnitNormRestriction (K := K)).app (op ⟨W, hV⟩) := by
  have hWK : W ≤ (RationalBase.negative (K := K) ≫ RationalBase.affine).opensRange := by
    rw [originalRationalNormOverlap_range]
    exact le_inf hW hV
  have hVL : W ≤ (RationalBase.positive (K := K) ≫ RationalBase.infinity).opensRange := by
    intro y hy
    have hyK := hWK hy
    change ∃ z, (RationalBase.negative ≫ RationalBase.affine) z = y at hyK
    change ∃ z, (RationalBase.positive ≫ RationalBase.infinity) z = y
    obtain ⟨z, hz⟩ := hyK
    exact ⟨z, (congrArg (fun f : Spec (CommRingCat.of K[T;T⁻¹]) ⟶ RationalBase.base => f z)
      originalRationalNormOverlap_target).symm.trans hz⟩
  let p := projection (K := K)
  let r := actualFiniteFreeAffineProjection K[T;T⁻¹] (OverlapAlgebra K)
  let b := affineInclusion (K := K)
  let c := infinityInclusion (K := K)
  let M := overlapUnitSheafNorm (K := K)
  have hA : toAffine (K := K) ≫ affineProjection (K := K) = r ≫ RationalBase.negative :=
    actualSpecNormProjectionSquare oppositeCoordinate (affineOverlapMap (K := K))
      (affineOverlapMap_base (K := K))
  have hB : toInfinity (K := K) ≫ infinityProjection (K := K) = r ≫ RationalBase.positive :=
    actualSpecNormProjectionSquare laurentCoordinate (infinityOverlapMap (K := K))
      (infinityOverlapMap_base (K := K))
  have hAR := nativeSchemeChartRefinedSquare p (affineProjection (K := K)) r
    b (toAffine (K := K)) RationalBase.affine RationalBase.negative
    (affineInclusion_projection (K := K)) hA
  have hBR := nativeSchemeChartRefinedSquare p (infinityProjection (K := K)) r
    c (toInfinity (K := K)) RationalBase.infinity RationalBase.positive
    (infinityInclusion_projection (K := K)) hB
  calc
    (affineChartUnitNormRestriction (K := K)).app (op ⟨W, hW⟩) =
        (nativeSchemeOpenChartUnitNormRestriction (RationalBase.negative ≫ RationalBase.affine)
          p r (toAffine (K := K) ≫ b) hAR M).app (op ⟨W, hWK⟩) :=
      nativeSchemeOpenChartUnitNormRestriction_refinement p (affineProjection (K := K)) r
        b (toAffine (K := K)) RationalBase.affine RationalBase.negative
        (affineUnitSheafNorm (K := K)) M
        (affineInclusion_projection (K := K)) hA
        (affineUnitSheafNorm_overlap (K := K)) W hW hWK
    _ = (nativeSchemeOpenChartUnitNormRestriction (RationalBase.positive ≫ RationalBase.infinity)
          p r (toInfinity (K := K) ≫ c) hBR M).app (op ⟨W, hVL⟩) :=
      chartUnitNormRestriction_congr p r (toAffine (K := K) ≫ b) (toInfinity (K := K) ≫ c)
        (RationalBase.negative ≫ RationalBase.affine)
        (RationalBase.positive ≫ RationalBase.infinity) hAR hBR M
        ((pushout.condition (f := toAffine (K := K)) (g := toInfinity (K := K)))) originalRationalNormOverlap_target W hWK hVL
    _ = (infinityChartUnitNormRestriction (K := K)).app (op ⟨W, hV⟩) :=
      (nativeSchemeOpenChartUnitNormRestriction_refinement p (infinityProjection (K := K)) r
        c (toInfinity (K := K)) RationalBase.infinity RationalBase.positive
        (infinityUnitSheafNorm (K := K)) M
        (infinityInclusion_projection (K := K)) hB
        (infinityUnitSheafNorm_overlap (K := K)) W hV hVL).symm

def unitSheafNorm : nativeSchemeUnitPushforward (projection (K := K)) ⟶
    ringUnitsSheaf (RationalBase.base (K := K)).sheaf :=
  ⟨nativeBinaryOpenSheafHom_glue
    (nativeSchemeUnitPushforward (projection (K := K))).obj
    (ringUnitsSheaf (RationalBase.base (K := K)).sheaf)
    RationalBase.affine.opensRange RationalBase.infinity.opensRange
    (affineChartUnitNormRestriction (K := K)) (infinityChartUnitNormRestriction (K := K))
    (chartUnitNorm_compatible (K := K)) originalRationalNormCharts_cover⟩

def nativePicardNorm : NativeGeometricPicard (curve (K := K)) →
    NativeGeometricPicard (RationalBase.base (K := K)) :=
  fun x => nativeZariskiHOneGeometricPicardAddEquiv (RationalBase.base (K := K))
    (Sheaf.H.map (unitSheafNorm (K := K)) 1 (directImagePicardClass x))

theorem nativePicardNorm_add (x y : NativeGeometricPicard (curve (K := K))) :
    nativePicardNorm (x + y) = nativePicardNorm x + nativePicardNorm y := by
  have hd : directImagePicardClass (x + y) = directImagePicardClass x + directImagePicardClass y :=
    (directImagePicardClassAddHom (K := K)).map_add x y
  unfold nativePicardNorm
  rw [hd, map_add, map_add]

def nativePicardNormAddHom : NativeGeometricPicard (curve (K := K)) →+
    NativeGeometricPicard (RationalBase.base (K := K)) :=
  AddMonoidHom.mk' nativePicardNorm nativePicardNorm_add

end Ladic.GaussianProper
