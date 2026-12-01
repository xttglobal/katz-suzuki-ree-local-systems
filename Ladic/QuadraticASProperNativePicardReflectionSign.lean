/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperReflection
import Ladic.QuadraticASProperNativePicardNorm
import Ladic.QuadraticASProperUnitNormTrace
import Ladic.NativeCartesianChartNormDeckTrace
import Ladic.NativeSchemeOverProjectionFramePullback
import Ladic.NativeSheafHOneFrameCoefficientClass
import Ladic.NativeGeometricPicardTatePullback
import Ree.OriginalRationalBaseNativePicardTateZero

/- The proper Gaussian norm/reflection acts on Picard cohomology. The
quadratic norm pullback is id plus reflection, so reflection is minus
identity on its Tate system. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Preadditive Opposite TopologicalSpace
open Ree.InfinityChart
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

private theorem chartNormRestriction_reflectionTrace
    {X Y A B : Scheme.{u}} (p : X ⟶ Y) (q : A ⟶ B) (b : A ⟶ X) (i : B ⟶ Y)
    [IsOpenImmersion b] [IsOpenImmersion i] (H : IsPullback q b i p)
    (N : nativeSchemeUnitPushforward q ⟶ ringUnitsSheaf B.sheaf)
    (d₁ : X ⟶ X) (e₁ : A ⟶ A)
    (hd₁ : d₁ ≫ p=p)
    (he₁ : e₁ ≫ q=q)
    (hb₁ : e₁ ≫ b=b ≫ d₁)
    (hN : N ≫ nativeSchemeOpenChartUnitCoefficient q =
      𝟙 ((TopCat.Sheaf.pushforward Ab.{u} q.base).obj (ringUnitsSheaf A.sheaf)) +
        nativeSchemeOverProjectionUnitEnd q e₁ he₁)
    (W : Y.Opens) (hW : W ≤ i.opensRange) :
    (nativeSchemeOpenChartUnitNormRestriction i p q b H.w.symm N).app (op ⟨W,hW⟩) ≫
        (nativeSchemeOpenChartUnitCoefficient p).hom.app (op W) =
      𝟙 (((TopCat.Sheaf.pushforward Ab.{u} p.base).obj (ringUnitsSheaf X.sheaf)).obj.obj (op W)) +
        (nativeSchemeOverProjectionUnitEnd p d₁ hd₁).hom.app (op W) := by
  let C := nativeSchemeCommutingSquareUnitPushforward p q b i H.w.symm
  let F := (TopCat.Sheaf.pushforward Ab.{u} p.base).obj (ringUnitsSheaf X.sheaf)
  let J := nativeSchemeOpenChartUnitCoefficient i
  let P := nativeSchemeOpenChartUnitCoefficient p
  let A₀ := (nativeSchemeOpenChartUnitNormRestriction i p q b H.w.symm N).app (op ⟨W,hW⟩)
  let M := (TopCat.Sheaf.pushforward Ab.{u} i.base).map N
  let L := (TopCat.Sheaf.pushforward Ab.{u} i.base).map (nativeSchemeOpenChartUnitCoefficient q)
  let D₁ := nativeSchemeOverProjectionUnitEnd p d₁ hd₁
  let E₁ := (TopCat.Sheaf.pushforward Ab.{u} i.base).map
    (nativeSchemeOverProjectionUnitEnd q e₁ he₁)
  let t := C.hom.app (op W)
  let j := J.hom.app (op W)
  let v := P.hom.app (op W)
  let m := M.hom.app (op W)
  let l := L.hom.app (op W)
  let δ₁ : F.obj.obj (op W) ⟶ F.obj.obj (op W) := D₁.hom.app (op W)
  let ε₁ := E₁.hom.app (op W)
  letI : IsIso t := nativeCartesianChartUnitCoefficient_isIso p q b i H W hW
  have hc : v ≫ t=j ≫ l := congrArg (fun η => η.hom.app (op W))
    (nativeSchemeCommutingSquareUnitCoefficient p q b i H.w.symm)
  have hp : A₀ ≫ j=t ≫ m := congrArg (fun η => η.app (op ⟨W,hW⟩))
    (nativeSchemeOpenChartUnitNormRestriction_projected i p q b H.w.symm N)
  have hn : m ≫ l=𝟙 _ + ε₁ := by
    have h := congrArg (fun η => ((TopCat.Sheaf.pushforward Ab.{u} i.base).map η).hom.app (op W)) hN
    exact h
  have hδ₁ : δ₁ ≫ t=t ≫ ε₁ := congrArg (fun η => η.hom.app (op W))
    (nativeSchemeOverProjectionUnitChartSquare p q b i H.w.symm d₁ e₁ hd₁ he₁ hb₁)
  change A₀ ≫ v=𝟙 (F.obj.obj (op W)) + δ₁
  apply (cancel_mono t).mp
  calc
    (A₀ ≫ v) ≫ t = A₀ ≫ (v ≫ t) := Category.assoc _ _ _
    _ = A₀ ≫ (j ≫ l) := congrArg (fun z => A₀ ≫ z) hc
    _ = (A₀ ≫ j) ≫ l := (Category.assoc _ _ _).symm
    _ = (t ≫ m) ≫ l := congrArg (fun z => z ≫ l) hp
    _ = t ≫ (m ≫ l) := Category.assoc _ _ _
    _ = t ≫ (𝟙 _ + ε₁) := congrArg (fun z => t ≫ z) hn
    _ = (𝟙 (F.obj.obj (op W)) + δ₁) ≫ t := by
      rw [Preadditive.comp_add, Preadditive.add_comp, Category.comp_id,
        Category.id_comp, hδ₁]

local instance gaussianReflectionSignHasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) Ab.{0}) := IsGrothendieckAbelian.hasExt _
variable {K : Type} [Field K] [CharP K 3]

def projectedReflectionUnitEnd : nativeSchemeUnitPushforward (projection (K := K)) ⟶
    nativeSchemeUnitPushforward (projection (K := K)) :=
  nativeSchemeOverProjectionUnitEnd projection reflection reflection_projection

private theorem affineNormRestriction_reflectionTrace
    (W : (RationalBase.base (K := K)).Opens) (hW : W ≤ RationalBase.affine.opensRange) :
    (affineChartUnitNormRestriction (K := K)).app (op ⟨W, hW⟩) ≫
      (nativeSchemeOpenChartUnitCoefficient (projection (K := K))).hom.app (op W) =
        𝟙 ((nativeSchemeUnitPushforward (projection (K := K))).obj.obj (op W)) +
          (projectedReflectionUnitEnd (K := K)).hom.app (op W) := by
  apply chartNormRestriction_reflectionTrace (projection (K := K)) affineProjection
    affineInclusion RationalBase.affine projection_affine_cartesian.flip
    (affineUnitSheafNorm (K := K)) reflection affineReflection reflection_projection
    (actualFiniteFreeAffineDeckOver K[X] (AffineAlgebra K)
      (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toAlgHom)
    affineInclusion_reflection.symm ?_ W hW
  exact affineChart_unitSheafNorm_trace

private theorem infinityNormRestriction_reflectionTrace
    (W : (RationalBase.base (K := K)).Opens) (hW : W ≤ RationalBase.infinity.opensRange) :
    (infinityChartUnitNormRestriction (K := K)).app (op ⟨W, hW⟩) ≫
      (nativeSchemeOpenChartUnitCoefficient (projection (K := K))).hom.app (op W) =
        𝟙 ((nativeSchemeUnitPushforward (projection (K := K))).obj.obj (op W)) +
          (projectedReflectionUnitEnd (K := K)).hom.app (op W) := by
  apply chartNormRestriction_reflectionTrace (projection (K := K)) infinityProjection
    infinityInclusion RationalBase.infinity projection_infinity_cartesian.flip
    (infinityUnitSheafNorm (K := K)) reflection infinityReflection reflection_projection
    (actualFiniteFreeAffineDeckOver K[X] (InfinityAlgebra K)
      (quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1)).toAlgHom)
    infinityInclusion_reflection.symm ?_ W hW
  exact infinityChart_unitSheafNorm_trace

theorem unitSheafNorm_reflectionTrace : unitSheafNorm (K := K) ≫
    nativeSchemeOpenChartUnitCoefficient projection =
      𝟙 (nativeSchemeUnitPushforward (projection (K := K))) + projectedReflectionUnitEnd := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext (nativeSchemeUnitPushforward (projection (K := K))).obj
    (nativeSchemeUnitPushforward (projection (K := K)))
    (nativeBinaryCoverBasis_isBasis RationalBase.affine.opensRange
      RationalBase.infinity.opensRange originalRationalNormCharts_cover)
  intro W
  rcases W.property with hA | hB
  · change (unitSheafNorm (K := K)).hom.app (op W.val) ≫
      (nativeSchemeOpenChartUnitCoefficient (projection (K := K))).hom.app (op W.val) =
        𝟙 ((nativeSchemeUnitPushforward (projection (K := K))).obj.obj (op W.val)) +
          (projectedReflectionUnitEnd (K := K)).hom.app (op W.val)
    rw [show (unitSheafNorm (K := K)).hom.app (op W.val) =
      (affineChartUnitNormRestriction (K := K)).app (op ⟨W.val, hA⟩) from
        nativeBinaryOpenSheafHom_glue_left _ _ _ _ _ _ _ originalRationalNormCharts_cover W.val hA]
    exact affineNormRestriction_reflectionTrace W.val hA
  · change (unitSheafNorm (K := K)).hom.app (op W.val) ≫
      (nativeSchemeOpenChartUnitCoefficient (projection (K := K))).hom.app (op W.val) =
        𝟙 ((nativeSchemeUnitPushforward (projection (K := K))).obj.obj (op W.val)) +
          (projectedReflectionUnitEnd (K := K)).hom.app (op W.val)
    rw [show (unitSheafNorm (K := K)).hom.app (op W.val) =
      (infinityChartUnitNormRestriction (K := K)).app (op ⟨W.val, hB⟩) from
        nativeBinaryOpenSheafHom_glue_right _ _ _ _ _ _ _ originalRationalNormCharts_cover W.val hB]
    exact infinityNormRestriction_reflectionTrace W.val hB

private def baseFramePullbackCoefficientHom
    (L : NativeGeometricLine (RationalBase.base (K := K))) :
    AbelianSheafTorsor.CoefficientHom (nativeZariskiUnitBaseChange (projection (K := K)))
      (nativeGeometricLineFrameTorsor (RationalBase.base (K := K)) L)
      (directImageFrameTorsor (nativeGeometricLinePullback (projection (K := K)) L)) where
  hom := nativeGeometricLineFramePullbackMap (projection (K := K)) L
  equivariant {U} a x := nativeGeometricLineFramePullbackMap_equivariant
    (projection (K := K)) L U a x

private theorem directImageLineClass_basePullback
    (L : NativeGeometricLine (RationalBase.base (K := K))) :
    directImageLineClass (nativeGeometricLinePullback (projection (K := K)) L) =
      Sheaf.H.map (nativeZariskiUnitBaseChange (projection (K := K))) 1
        (nativeSheafHOneTorsorClass (ringUnitsSheaf (RationalBase.base (K := K)).sheaf)
          (nativeGeometricLineFrameTorsor (RationalBase.base (K := K)) L)) :=
  (nativeSheafHOneFrameClass_coefficient_map _ _ _ (baseFramePullbackCoefficientHom L)).symm

private theorem directImagePicardClass_basePullback
    (x : NativeGeometricPicard (RationalBase.base (K := K))) :
    directImagePicardClass (nativeGeometricPicardPullback (projection (K := K)) x) =
      Sheaf.H.map (nativeZariskiUnitBaseChange (projection (K := K))) 1
        ((nativeZariskiHOneGeometricPicardAddEquiv (RationalBase.base (K := K))).symm x) := by
  refine Quotient.inductionOn x (fun L => ?_)
  exact (directImageLineClass_basePullback L).trans
    (congrArg (Sheaf.H.map (nativeZariskiUnitBaseChange (projection (K := K))) 1)
      (nativeGeometricLineFrameTorsor_cohomologyClass (RationalBase.base (K := K)) L))

private def reflectionFrameCoefficientHom (L : NativeGeometricLine (curve (K := K))) :
    AbelianSheafTorsor.CoefficientHom (projectedReflectionUnitEnd (K := K))
      (directImageFrameTorsor L)
      (directImageFrameTorsor (nativeGeometricLinePullback (reflection (K := K)) L)) :=
  nativeSchemeOverProjectionFramePullbackCoefficientHom projection reflection reflection_projection L
    (directImageFrame_locallyNonempty L)
    (directImageFrame_locallyNonempty (nativeGeometricLinePullback reflection L))

private theorem directImagePicardClass_reflectionPullback
    (x : NativeGeometricPicard (curve (K := K))) :
    directImagePicardClass (nativeGeometricPicardPullback (reflection (K := K)) x) =
      Sheaf.H.map (projectedReflectionUnitEnd (K := K)) 1 (directImagePicardClass x) := by
  refine Quotient.inductionOn x (fun L => ?_)
  exact (nativeSheafHOneFrameClass_coefficient_map _ _ _ (reflectionFrameCoefficientHom L)).symm

theorem nativePicardNorm_pullback_reflectionSum (x : NativeGeometricPicard (curve (K := K))) :
    nativeGeometricPicardPullback (projection (K := K)) (nativePicardNorm x) =
      x + nativeGeometricPicardPullback (reflection (K := K)) x := by
  let F := nativeSchemeUnitPushforward (projection (K := K))
  let N := unitSheafNorm (K := K)
  let C := nativeZariskiUnitBaseChange (projection (K := K))
  let D := directImagePicardClassAddHom (K := K)
  let E := nativeZariskiHOneGeometricPicardAddEquiv (RationalBase.base (K := K))
  let δ := projectedReflectionUnitEnd (K := K)
  let y := nativeGeometricPicardPullback (reflection (K := K)) x
  have hc : N ≫ C = (𝟙 F) + δ := unitSheafNorm_reflectionTrace
  have ht : Sheaf.H.map C 1 (Sheaf.H.map N 1 (D x)) =
      D x + Sheaf.H.map δ 1 (D x) := by
    have ha := Sheaf.H.map_add_apply (𝟙 F : F ⟶ F) δ (D x)
    have hi : Sheaf.H.map (𝟙 F : F ⟶ F) 1 (D x) = D x := Sheaf.H.map_id_apply (D x)
    exact (Sheaf.H.map_comp_apply N C (D x)).symm.trans
      ((congrArg (fun f => Sheaf.H.map f 1 (D x)) hc).trans
        (ha.trans (congrArg (fun z => z + Sheaf.H.map δ 1 (D x)) hi)))
  have hn : E.symm (nativePicardNorm x) = Sheaf.H.map N 1 (D x) := E.symm_apply_apply _
  have hd : D y = Sheaf.H.map δ 1 (D x) := directImagePicardClass_reflectionPullback x
  apply directImagePicardClass_injective
  calc
    _ = Sheaf.H.map C 1 (E.symm (nativePicardNorm x)) := directImagePicardClass_basePullback _
    _ = Sheaf.H.map C 1 (Sheaf.H.map N 1 (D x)) := congrArg (Sheaf.H.map C 1) hn
    _ = D x + Sheaf.H.map δ 1 (D x) := ht
    _ = D x + D y := congrArg (fun z => D x + z) hd.symm
    _ = D (x + y) := (D.map_add x y).symm

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem nativePicardTate_reflection_sum_zero
    (x : additiveTorsionTate (NativeGeometricPicard (curve (K := K))) ℓ) :
    x + additiveTorsionTateLinearMap (nativeGeometricPicardPullbackHom (reflection (K := K))) ℓ x = 0 := by
  have hz : additiveTorsionTateLinearMap (nativePicardNormAddHom (K := K)) ℓ x = 0 :=
    originalRationalBaseNativePicardTate_zero ℓ _
  apply Subtype.ext
  funext r
  apply Subtype.ext
  have hr := congrArg (fun t => (t.val r).val) hz
  change nativePicardNorm (x.val r).val = 0 at hr
  change (x.val r).val + nativeGeometricPicardPullback (reflection (K := K)) (x.val r).val = 0
  exact (nativePicardNorm_pullback_reflectionSum (x.val r).val).symm.trans
    ((congrArg (nativeGeometricPicardPullback (projection (K := K))) hr).trans
      (nativeGeometricPicardPullback_zero (projection (K := K))))

theorem nativePicardTate_reflection_neg
    (x : additiveTorsionTate (NativeGeometricPicard (curve (K := K))) ℓ) :
    additiveTorsionTateLinearMap (nativeGeometricPicardPullbackHom (reflection (K := K))) ℓ x = -x := by
  have h := nativePicardTate_reflection_sum_zero ℓ x
  calc
    _ = -x + (x + additiveTorsionTateLinearMap
      (nativeGeometricPicardPullbackHom (reflection (K := K))) ℓ x) := by abel
    _ = -x := by rw [h, add_zero]

theorem nativePicardRationalTate_reflection_neg
    (x : ℚ_[ℓ] ⊗[ℤ_[ℓ]] additiveTorsionTate (NativeGeometricPicard (curve (K := K))) ℓ) :
    (additiveTorsionTateLinearMap (nativeGeometricPicardPullbackHom (reflection (K := K))) ℓ).baseChange
      ℚ_[ℓ] x = -x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp only [map_zero, neg_zero]
  · intro a v
    rw [LinearMap.baseChange_tmul, nativePicardTate_reflection_neg, TensorProduct.tmul_neg]
  · intro a b ha hb
    rw [map_add, ha, hb, neg_add]

end Ladic.GaussianProper
