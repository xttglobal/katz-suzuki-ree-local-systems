/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperInfinitySquaredFrames
import Ladic.QuadraticASProperNormDegree
import Ladic.NativeCartierBinaryBaseCoefficient
import Ladic.NativeOpenChartRangeCoefficient
import Ladic.NativeCartierPowerPicard
import Ree.NativeRationalBaseMonomialLine

/- The doubled infinity line is the structural pullback of the base
monomial line of degree −1. The norm therefore computes the infinity
degree −1, without a divisor-degree hypothesis. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Ree.InfinityChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
local instance gaussianInfinityDegreeHasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) Ab.{0}) :=
  IsGrothendieckAbelian.hasExt _
variable {K : Type} [Field K] [CharP K 3]

private theorem chartRestrictionCoordinate {R T : CommRingCat} {X : Scheme}
    (f : Spec R ⟶ X) (g : Spec T ⟶ Spec R) (j : Spec T ⟶ X)
    (α : R ⟶ T) [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion j]
    (hg : g = Spec.map α) (hj : g ≫ f = j)
    (U : X.Opens) (hU : j.opensRange = U) (hi : U ≤ f.opensRange) (r : R) :
    (X.presheaf.mapIso (eqToIso hU).op ≪≫ openAffineChartSectionsIso j).hom
      (X.presheaf.map (homOfLE hi).op ((openAffineChartSectionsIso f).inv r)) = α r := by
  have hi' : j.opensRange ≤ f.opensRange := hU.symm ▸ hi
  have hc := openAffineChartSectionsIso_restrict_of_map f g j α hg hj (homOfLE hi')
  have hv := ConcreteCategory.congr_hom hc ((openAffineChartSectionsIso f).inv r)
  have hr : (openAffineChartSectionsIso j).hom
      (X.presheaf.map (homOfLE hi').op ((openAffineChartSectionsIso f).inv r)) = α r :=
    hv.trans (congrArg α (Iso.inv_hom_id_apply (openAffineChartSectionsIso f) r))
  change (openAffineChartSectionsIso j).hom
    (X.presheaf.map (eqToHom hU).op
      (X.presheaf.map (homOfLE hi).op ((openAffineChartSectionsIso f).inv r))) = α r
  rw [← Functor.map_comp_apply, ← op_comp]
  exact (congrArg (fun q => (openAffineChartSectionsIso j).hom
    (X.presheaf.map q.op ((openAffineChartSectionsIso f).inv r)))
      (Subsingleton.elim (eqToHom hU ≫ homOfLE hi) (homOfLE hi'))).trans hr

theorem projection_affine_range : projection (K := K) ⁻¹ᵁ RationalBase.affine.opensRange =
    (affineInclusion (K := K)).opensRange := by
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (projection_affine_cartesian (K := K)).flip
    (⊤ : (Spec (.of K[X])).Opens)
  simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] using h.symm

theorem projection_infinity_range : projection (K := K) ⁻¹ᵁ RationalBase.infinity.opensRange =
    (infinityInclusion (K := K)).opensRange := by
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (projection_infinity_cartesian (K := K)).flip
    (⊤ : (Spec (.of K[X])).Opens)
  simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] using h.symm

private def squaredAffineRangeFrame := nativeOverFrameOpenTransport
  (affineInclusion (K := K)).image_top_eq_opensRange.symm
    (infinitySquaredAffineFrame (K := K))

private def squaredInfinityRangeFrame := nativeOverFrameOpenTransport
  (infinityInclusion (K := K)).image_top_eq_opensRange.symm
    (infinitySquaredInfinityFrame (K := K))

private theorem squaredAffineRangeFrame_coefficient : nativeOverUnitEndomorphismCoefficient
    (affineInclusion (K := K)).opensRange
      ((squaredAffineRangeFrame (K := K)).inv ≫
        (idealSheafModuleι (infinityIdeal (K := K) ^ 2)).over affineInclusion.opensRange) = 1 := by
  exact (nativeOverFrameTransport_coefficient (idealSheafModuleι (infinityIdeal (K := K) ^ 2))
    affineInclusion.image_top_eq_opensRange.symm infinitySquaredAffineFrame).trans
      ((congrArg ((curve (K := K)).presheaf.map _) infinitySquaredAffineFrame_coefficient).trans
        (map_one _))

private theorem squaredInfinityRangeFrame_coefficient : nativeOverUnitEndomorphismCoefficient
    (infinityInclusion (K := K)).opensRange
      ((squaredInfinityRangeFrame (K := K)).inv ≫
        (idealSheafModuleι (infinityIdeal (K := K) ^ 2)).over infinityInclusion.opensRange) =
      nativeOpenChartRangeRingEquiv (infinityInclusion (K := K))
        (algebraMap K[X] (InfinityAlgebra K) X) := by
  exact (nativeOverFrameTransport_coefficient (idealSheafModuleι (infinityIdeal (K := K) ^ 2))
    infinityInclusion.image_top_eq_opensRange.symm infinitySquaredInfinityFrame).trans
      ((congrArg ((curve (K := K)).presheaf.map _) infinitySquaredInfinityFrame_coefficient).trans
        (nativeOpenChartRangeRingEquiv_coefficient infinityInclusion _))

private def squaredAffineBaseFrame := nativeOverFrameOpenTransport
  (projection_affine_range (K := K)) (squaredAffineRangeFrame (K := K))

private def squaredInfinityBaseFrame := nativeOverFrameOpenTransport
  (projection_infinity_range (K := K)) (squaredInfinityRangeFrame (K := K))

private theorem squaredAffineBaseFrame_coefficient : nativeOverUnitEndomorphismCoefficient
    (projection (K := K) ⁻¹ᵁ RationalBase.affine.opensRange)
      ((squaredAffineBaseFrame (K := K)).inv ≫
        (idealSheafModuleι (infinityIdeal (K := K) ^ 2)).over
          (projection ⁻¹ᵁ RationalBase.affine.opensRange)) = 1 := by
  exact (nativeOverFrameTransport_coefficient (idealSheafModuleι (infinityIdeal (K := K) ^ 2))
    projection_affine_range squaredAffineRangeFrame).trans
      ((congrArg ((curve (K := K)).presheaf.map _) squaredAffineRangeFrame_coefficient).trans
        (map_one _))

private theorem squaredInfinityBaseFrame_coefficient : nativeOverUnitEndomorphismCoefficient
    (projection (K := K) ⁻¹ᵁ RationalBase.infinity.opensRange)
      ((squaredInfinityBaseFrame (K := K)).inv ≫
        (idealSheafModuleι (infinityIdeal (K := K) ^ 2)).over
          (projection ⁻¹ᵁ RationalBase.infinity.opensRange)) =
      (projection (K := K)).app RationalBase.infinity.opensRange
        (nativeOpenChartRangeRingEquiv (RationalBase.infinity (K := K)) (X : K[X])) := by
  have hn := nativeOpenChartRangeCoefficient_naturality RationalBase.infinity infinityInclusion
    (projection (K := K)) (algebraMap K[X] (InfinityAlgebra K))
      infinityInclusion_projection projection_infinity_range.ge (X : K[X])
  exact (nativeOverFrameOpenTransport_coefficient projection RationalBase.infinity.opensRange
    projection_infinity_range (idealSheafModuleι (infinityIdeal (K := K) ^ 2))
    squaredInfinityRangeFrame _ (hn.trans squaredInfinityRangeFrame_coefficient.symm)).symm

private theorem baseInfinityCoordinate_overlap :
    (RationalBase.nativeRationalBaseOverlapSectionsIso (K := K)).hom
      ((RationalBase.base (K := K)).presheaf.map
        (homOfLE (inf_le_right : RationalBase.affine.opensRange ⊓ RationalBase.infinity.opensRange ≤
          RationalBase.infinity.opensRange)).op
          (nativeOpenChartRangeRingEquiv (RationalBase.infinity (K := K)) (X : K[X]))) =
      LaurentPolynomial.T 1 := by
  exact (chartRestrictionCoordinate RationalBase.infinity RationalBase.positive
    (RationalBase.negative (K := K) ≫ RationalBase.affine)
    (CommRingCat.ofHom (laurentCoordinate (K := K))) rfl
    (originalRationalNormOverlap_target (K := K)).symm
    (RationalBase.affine.opensRange ⊓ RationalBase.infinity.opensRange)
    originalRationalNormOverlap_range inf_le_right (X : K[X])).trans
      (by
        change Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) (X : K[X]) =
          LaurentPolynomial.T 1
        exact Polynomial.eval₂_X (LaurentPolynomial.C : K →+* LaurentPolynomial K)
          (LaurentPolynomial.T 1 : LaurentPolynomial K))

private theorem baseMonomialMinusOne_transition :
    nativeGeometricLineFrameTransition (RationalBase.base (K := K))
      (RationalBase.nativeRationalBaseMonomialLine (K := K) (-1))
        RationalBase.affine.opensRange RationalBase.infinity.opensRange
          (RationalBase.nativeRationalBaseMonomialLine_affineFrame (K := K) (-1))
          (RationalBase.nativeRationalBaseMonomialLine_infinityFrame (K := K) (-1)) *
      (RationalBase.base (K := K)).presheaf.map (homOfLE inf_le_right).op
        (nativeOpenChartRangeRingEquiv (RationalBase.infinity (K := K)) (X : K[X])) = 1 := by
  rw [RationalBase.nativeRationalBaseMonomialLine_frameTransition]
  let E := (RationalBase.nativeRationalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv
  apply E.injective
  rw [map_mul, map_one]
  have hu : E (RationalBase.nativeRationalBaseOverlapMonomialUnit (K := K) (-1)).val =
      LaurentPolynomial.T (-1) := E.apply_symm_apply _
  have hx : E ((RationalBase.base (K := K)).presheaf.map (homOfLE inf_le_right).op
      (nativeOpenChartRangeRingEquiv (RationalBase.infinity (K := K)) (X : K[X]))) =
      LaurentPolynomial.T 1 := baseInfinityCoordinate_overlap
  rw [hu, hx, ← LaurentPolynomial.T_add]
  norm_num

private def infinitySquaredBaseCoefficientHom :
    AbelianSheafTorsor.CoefficientHom (nativeZariskiUnitBaseChange (projection (K := K)))
      (nativeGeometricLineFrameTorsor (RationalBase.base (K := K))
        (RationalBase.nativeRationalBaseMonomialLine (K := K) (-1)))
      (directImageFrameTorsor (effectiveCartierNativeLine (nativeEffectiveCartierPower
        (infinityCartier (K := K)) 2))) :=
  nativeCartierBinaryBaseCoefficientHom projection (nativeEffectiveCartierPower infinityCartier 2)
    (RationalBase.nativeRationalBaseMonomialLine (-1))
    RationalBase.affine.opensRange RationalBase.infinity.opensRange originalRationalNormCharts_cover
    (RationalBase.nativeRationalBaseMonomialLine_affineFrame (-1))
    (RationalBase.nativeRationalBaseMonomialLine_infinityFrame (-1))
    squaredAffineBaseFrame squaredInfinityBaseFrame
    (nativeOpenChartRangeRingEquiv RationalBase.infinity (X : K[X]))
    squaredAffineBaseFrame_coefficient squaredInfinityBaseFrame_coefficient
    baseMonomialMinusOne_transition (directImageFrame_locallyNonempty _)

theorem infinitySquared_basePullback :
    2 • nativeGeometricPicardMk (curve (K := K)) (infinityLine (K := K)) =
      nativeGeometricPicardPullback (projection (K := K))
        (nativeGeometricPicardMk (RationalBase.base (K := K))
          (RationalBase.nativeRationalBaseMonomialLine (K := K) (-1))) := by
  let L := RationalBase.nativeRationalBaseMonomialLine (K := K) (-1)
  let D := nativeEffectiveCartierPower (infinityCartier (K := K)) 2
  let c : AbelianSheafTorsor.CoefficientHom (nativeZariskiUnitBaseChange (projection (K := K)))
      (nativeGeometricLineFrameTorsor (RationalBase.base (K := K)) L)
      (directImageFrameTorsor (nativeGeometricLinePullback projection L)) := {
    hom := nativeGeometricLineFramePullbackMap projection L
    equivariant := fun {U} a x => nativeGeometricLineFramePullbackMap_equivariant
      projection L U a x }
  have hD := nativeSheafHOneFrameClass_coefficient_map _ _ _
    (infinitySquaredBaseCoefficientHom (K := K))
  have hL := nativeSheafHOneFrameClass_coefficient_map _ _ _ c
  have h := directImageLineClass_picardFaithful (effectiveCartierNativeLine D)
    (nativeGeometricLinePullback projection L) (hD.symm.trans hL)
  exact (nativeEffectiveCartierPower_picard (infinityCartier (K := K)) 2).symm.trans h

theorem normDegree_infinity : normDegree (nativeGeometricPicardMk
    (curve (K := K)) (infinityLine (K := K))) = -1 := by
  have h := congrArg (normDegree (K := K)) (infinitySquared_basePullback (K := K))
  rw [map_nsmul, normDegree_basePullback,
    RationalBase.nativeRationalBaseMonomialLine_degree] at h
  change 2 * normDegree (nativeGeometricPicardMk (curve (K := K)) infinityLine) = 2 * (-1 : ℤ) at h
  omega

end Ladic.GaussianProper
