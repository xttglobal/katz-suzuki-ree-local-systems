/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperNativePicardNorm
import Ladic.ActualFiniteFreeAffineUnitNormBaseDegree
import Ladic.ActualFiniteFreeAffineUnitBaseChangeCoefficient
import Ladic.NativeSchemeChartUnitNormBaseDegree
import Ladic.NativeGeometricLineFramePullbackMap
import Ladic.NativeSheafHOneFrameCoefficientClass
import Ladic.SheafCohomologyNsmulIdentity
import Ree.NativeRationalBasePicardTransitionDegree

/- The Gaussian proper Picard norm preserves the rank-two base pullback
law. Composing with the rational-base Laurent degree gives an integer
homomorphism, with no chosen degree hypothesis. Its infinity value still
requires the ramification Cartier comparison. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Ree.InfinityChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
local instance gaussianNormDegreeHasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) Ab.{0}) :=
  IsGrothendieckAbelian.hasExt _
variable {K : Type} [Field K] [CharP K 3]

private theorem chartNorm_base (a : K[X]) :
    nativeSchemeOpenChartUnitCoefficient
        (actualFiniteFreeAffineProjection K[X] (QuadraticKummerAlgebra a)) ≫
      actualFiniteFreeAffineUnitSheafNorm K[X] (QuadraticKummerAlgebra a) =
        2 • 𝟙 (ringUnitsSheaf (Spec (.of K[X])).sheaf) := by
  rw [← actualFiniteFreeAffineUnitBaseChange_coefficient]
  have h := actualFiniteFreeAffineUnitNorm_base K[X] (QuadraticKummerAlgebra a)
  rw [quadraticKummerAlgebra_finrank] at h
  exact h

theorem unitSheafNorm_base : nativeSchemeOpenChartUnitCoefficient (projection (K := K)) ≫
    unitSheafNorm = 2 • 𝟙 (ringUnitsSheaf (RationalBase.base (K := K)).sheaf) := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext (ringUnitsSheaf (RationalBase.base (K := K)).sheaf).obj
    (ringUnitsSheaf (RationalBase.base (K := K)).sheaf)
    (nativeBinaryCoverBasis_isBasis RationalBase.affine.opensRange
      RationalBase.infinity.opensRange originalRationalNormCharts_cover)
  intro W
  rcases W.property with hA | hB
  · change (nativeSchemeOpenChartUnitCoefficient (projection (K := K))).hom.app (op W.val) ≫
      (unitSheafNorm (K := K)).hom.app (op W.val) =
        2 • 𝟙 ((ringUnitsSheaf (RationalBase.base (K := K)).sheaf).obj.obj (op W.val))
    rw [show (unitSheafNorm (K := K)).hom.app (op W.val) =
      (affineChartUnitNormRestriction (K := K)).app (op ⟨W.val, hA⟩) from
        nativeBinaryOpenSheafHom_glue_left _ _ _ _ _ _ _ originalRationalNormCharts_cover W.val hA]
    exact nativeSchemeOpenChartUnitNormRestriction_base projection affineProjection affineInclusion
      RationalBase.affine affineUnitSheafNorm 2 affineInclusion_projection
      (chartNorm_base (X ^ 3 - X : K[X])) W.val hA
  · change (nativeSchemeOpenChartUnitCoefficient (projection (K := K))).hom.app (op W.val) ≫
      (unitSheafNorm (K := K)).hom.app (op W.val) =
        2 • 𝟙 ((ringUnitsSheaf (RationalBase.base (K := K)).sheaf).obj.obj (op W.val))
    rw [show (unitSheafNorm (K := K)).hom.app (op W.val) =
      (infinityChartUnitNormRestriction (K := K)).app (op ⟨W.val, hB⟩) from
        nativeBinaryOpenSheafHom_glue_right _ _ _ _ _ _ _ originalRationalNormCharts_cover W.val hB]
    exact nativeSchemeOpenChartUnitNormRestriction_base projection infinityProjection infinityInclusion
      RationalBase.infinity infinityUnitSheafNorm 2 infinityInclusion_projection
      (chartNorm_base (X - X ^ 3 : K[X])) W.val hB

private def normBaseFramePullbackHom (L : NativeGeometricLine (RationalBase.base (K := K))) :
    AbelianSheafTorsor.CoefficientHom (nativeZariskiUnitBaseChange (projection (K := K)))
      (nativeGeometricLineFrameTorsor (RationalBase.base (K := K)) L)
      (directImageFrameTorsor (nativeGeometricLinePullback (projection (K := K)) L)) where
  hom := nativeGeometricLineFramePullbackMap (projection (K := K)) L
  equivariant {U} a x := nativeGeometricLineFramePullbackMap_equivariant
    (projection (K := K)) L U a x

theorem nativePicardNorm_basePullback
    (x : NativeGeometricPicard (RationalBase.base (K := K))) :
    nativePicardNorm (nativeGeometricPicardPullback (projection (K := K)) x) = 2 • x := by
  refine Quotient.inductionOn x (fun L => ?_)
  let F := ringUnitsSheaf (RationalBase.base (K := K)).sheaf
  let E := nativeZariskiHOneGeometricPicardAddEquiv (RationalBase.base (K := K))
  let z := nativeSheafHOneTorsorClass F (nativeGeometricLineFrameTorsor (RationalBase.base (K := K)) L)
  have hp : directImageLineClass (nativeGeometricLinePullback (projection (K := K)) L) =
      Sheaf.H.map (nativeZariskiUnitBaseChange (projection (K := K))) 1 z :=
    (nativeSheafHOneFrameClass_coefficient_map _ _ _ (normBaseFramePullbackHom L)).symm
  have hc : nativeZariskiUnitBaseChange (projection (K := K)) ≫ unitSheafNorm = 2 • 𝟙 F :=
    unitSheafNorm_base
  have h : Sheaf.H.map unitSheafNorm 1
      (Sheaf.H.map (nativeZariskiUnitBaseChange (projection (K := K))) 1 z) = 2 • z :=
    (Sheaf.H.map_comp_apply (nativeZariskiUnitBaseChange (projection (K := K)))
      (unitSheafNorm (K := K)) z).symm.trans
      ((congrArg (fun q => Sheaf.H.map q 1 z) hc).trans (sheafH_map_nsmul_identity F 2 1 z))
  change E (Sheaf.H.map unitSheafNorm 1
    (directImageLineClass (nativeGeometricLinePullback (projection (K := K)) L))) = _
  rw [hp]
  exact (congrArg E h).trans ((map_nsmul E.toAddMonoidHom 2 z).trans
    (congrArg (fun t => 2 • t) (nativeGeometricLineFrameTorsor_picardClass
      (RationalBase.base (K := K)) L)))

def normDegree : NativeGeometricPicard (curve (K := K)) →+ ℤ :=
  (RationalBase.nativeRationalBasePicardTransitionDegree (K := K)).comp nativePicardNormAddHom

theorem normDegree_basePullback (x : NativeGeometricPicard (RationalBase.base (K := K))) :
    normDegree (nativeGeometricPicardPullback (projection (K := K)) x) =
      2 • RationalBase.nativeRationalBasePicardTransitionDegree x := by
  change RationalBase.nativeRationalBasePicardTransitionDegree
    (nativePicardNorm (nativeGeometricPicardPullback projection x)) = _
  rw [nativePicardNorm_basePullback, map_nsmul]

end Ladic.GaussianProper
