/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASGaussianAffineDedekind
import Ladic.NativeAffineFiniteQuotientClosedExtension
import Ladic.NativeAffineQuotientKernelIdeal
import Ladic.NativeAffineIdealCartierRegular
import Ladic.CartierNativeGeometricLine
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.AlgebraicGeometry.Noetherian

/- Every nonzero Gaussian affine ideal has a finite zero algebra and
extends as an effective Cartier ideal on the same proper Gaussian
completion. Smith decomposition proves finiteness, and the finite closed
zero scheme produces the extension. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory AlgebraicGeometry
open Ree.InfinityChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

private theorem specMap_algebraMap_comp {F R S : Type} [CommRing F] [CommRing R]
    [CommRing S] [Algebra F R] [Algebra R S] [Algebra F S] [IsScalarTower F R S] :
    Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F R)) =
    Spec.map (CommRingCat.ofHom (algebraMap F S)) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x =>
    (IsScalarTower.algebraMap_apply F R S x).symm))

theorem affineInclusion_structure : affineInclusion (K := K) ≫ structureMap =
    Spec.map (CommRingCat.ofHom (algebraMap K (AffineAlgebra K))) := by
  calc
    _ = affineProjection ≫ RationalBase.affine ≫ RationalBase.structureMap := by
      rw [structureMap, ← Category.assoc, affineInclusion_projection, Category.assoc]
    _ = affineProjection ≫ RationalBase.constants := by rw [RationalBase.affine_structure]
    _ = _ := specMap_algebraMap_comp (F := K) (R := K[X]) (S := AffineAlgebra K)

theorem infinityInclusion_structure : infinityInclusion (K := K) ≫ structureMap =
    Spec.map (CommRingCat.ofHom (algebraMap K (InfinityAlgebra K))) := by
  calc
    _ = infinityProjection ≫ RationalBase.infinity ≫ RationalBase.structureMap := by
      rw [structureMap, ← Category.assoc, infinityInclusion_projection, Category.assoc]
    _ = infinityProjection ≫ RationalBase.constants := by rw [RationalBase.infinity_structure]
    _ = _ := specMap_algebraMap_comp (F := K) (R := K[X]) (S := InfinityAlgebra K)

instance curve_isLocallyNoetherian : IsLocallyNoetherian (curve (K := K)) :=
  LocallyOfFiniteType.isLocallyNoetherian (structureMap (K := K))

instance curve_isNoetherian : IsNoetherian (curve (K := K)) := by
  letI : CompactSpace (curve (K := K)) :=
    QuasiCompact.compactSpace_of_compactSpace (structureMap (K := K))
  exact ⟨⟩

private def affineIdealBasis : Module.Basis (Fin 2) K[X] (AffineAlgebra K) :=
  (quadraticKummerPowerBasis (X ^ 3 - X : K[X])).basis.reindex
    (finCongr (quadraticKummerPolynomial_natDegree (X ^ 3 - X : K[X])))

theorem affineIdealQuotient_finite (I : Ideal (AffineAlgebra K)) (hI : I ≠ ⊥) :
    Module.Finite K (AffineAlgebra K ⧸ I) := by
  letI : ∀ i : Fin 2, Module.Finite K
      (K[X] ⧸ Ideal.span ({I.smithCoeffs (affineIdealBasis (K := K)) hI i} : Set K[X])) :=
    fun i => PowerBasis.finite (AdjoinRoot.powerBasis
      (I.smithCoeffs_ne_zero (affineIdealBasis (K := K)) hI i))
  let e := (Ideal.quotientEquivPiSpan I (affineIdealBasis (K := K)) hI).restrictScalars K
  exact Module.Finite.of_injective e.toLinearMap e.injective

def affineIdealExtension (I : Ideal (AffineAlgebra K)) :
    (curve (K := K)).IdealSheafData :=
  (nativeAffineFiniteQuotientInclusion (affineInclusion (K := K)) I).ker

theorem affineIdealExtension_affine (I : Ideal (AffineAlgebra K)) :
    (affineIdealExtension I).comap (affineInclusion (K := K)) =
      affineIdealSheaf (CommRingCat.of (AffineAlgebra K)) I :=
  nativeAffineQuotient_kernel_extension_restrict I (affineInclusion (K := K))

theorem affineIdealExtension_regular (I : Ideal (AffineAlgebra K)) (hI : I ≠ ⊥) :
    IsLocallyPrincipalRegularIdealSheaf (affineIdealExtension I) := by
  apply nativeAffineIdealCartierRegular (affineInclusion (K := K))
    (affineIdealExtension I) I hI (affineIdealExtension_affine I)
  intro x hx
  letI := affineIdealQuotient_finite I hI
  exact nativeAffineFiniteQuotient_kernel_stalk_top (K := K)
    (affineInclusion (K := K)) (structureMap (K := K)) affineInclusion_structure I x hx

def affineIdealCartier (I : Ideal (AffineAlgebra K)) (hI : I ≠ ⊥) :
    EffectiveCartierDivisorData (curve (K := K)) :=
  ⟨affineIdealExtension I, affineIdealExtension_regular I hI⟩

def affineIdealLine (I : Ideal (AffineAlgebra K)) (hI : I ≠ ⊥) :
    NativeGeometricLine (curve (K := K)) :=
  effectiveCartierNativeLine (affineIdealCartier I hI)

end Ladic.GaussianProper
