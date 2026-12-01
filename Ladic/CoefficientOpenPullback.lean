/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenLocalization
public import Ladic.ProetaleSliceDirectImage

@[expose] public section

/-! # Slice restriction is the coefficient inverse image

For a weakly etale site object, the slice restriction is left adjoint to
geometric direct image, by the established slice direct-image comparison.
Uniqueness of left adjoints identifies it with the constructed inverse image.
For open immersions this identifies the exact restriction and the right
adjoint of extension by zero with the geometric pullback. The boundary
sequence can therefore be stated using that pullback, and the boundary
quotient has zero inverse image. This is the standard ringed-site
localization formalism of Stacks 18.19.1, not a new result.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (U : X.ProEt)

noncomputable def largeCoefficientSliceRestriction :
    SheafOfModules.{u + 1} (largeCoefficientRing X K) ⥤
      SheafOfModules.{u + 1} (largeCoefficientRing U.left K) :=
  SheafOfModules.overFunctor (largeCoefficientRing X K) U ⋙
    (proetaleSliceModuleEquivalence.{u,u + 1,u + 1} U (ULift.{u + 1} K)).functor

noncomputable def largeCoefficientSliceRestrictionPushforwardAdjunction :
    largeCoefficientSliceRestriction K U ⊣ largeCoefficientPushforward K U.hom :=
  ((SheafOfModules.overPushforwardOverAdj (R := largeCoefficientRing X K) U).comp
    (proetaleSliceModuleEquivalence.{u,u + 1,u + 1} U (ULift.{u + 1} K)).toAdjunction).ofNatIsoRight
      (proetaleSliceDirectImageIso U (ULift.{u + 1} K))

noncomputable def largeCoefficientSliceRestrictionIsoPullback :
    largeCoefficientSliceRestriction K U ≅ largeCoefficientPullback K U.hom :=
  Adjunction.leftAdjointUniq (largeCoefficientSliceRestrictionPushforwardAdjunction K U)
    (largeCoefficientPullbackAdjunction K U.hom)

variable {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

noncomputable def largeCoefficientOpenRestrictionIsoPullback :
    largeCoefficientOpenRestriction K j ≅ largeCoefficientPullback K j :=
  largeCoefficientSliceRestrictionIsoPullback K (ProEt.mk j)

noncomputable def largeCoefficientOpenExtensionPullbackAdjunction :
    largeCoefficientOpenExtension K j ⊣ largeCoefficientPullback K j :=
  (largeCoefficientOpenExtensionAdjunction K j).ofNatIsoRight
    (largeCoefficientOpenRestrictionIsoPullback K j)

theorem largeCoefficientOpenExtensionPullbackAdjunction_counit_app
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    (largeCoefficientOpenExtensionPullbackAdjunction K j).counit.app M =
      (largeCoefficientOpenExtension K j).map ((largeCoefficientOpenRestrictionIsoPullback K j).inv.app M) ≫
        (largeCoefficientOpenExtensionAdjunction K j).counit.app M := rfl

instance largeCoefficientOpenPullback_additive : (largeCoefficientPullback K j).Additive :=
  Functor.additive_of_iso (largeCoefficientOpenRestrictionIsoPullback K j)

instance largeCoefficientOpenPullback_preservesFiniteLimits :
    PreservesFiniteLimits (largeCoefficientPullback K j) :=
  preservesFiniteLimits_of_natIso (largeCoefficientOpenRestrictionIsoPullback K j)

instance largeCoefficientOpenPullback_preservesFiniteColimits :
    PreservesFiniteColimits (largeCoefficientPullback K j) :=
  preservesFiniteColimits_of_natIso (largeCoefficientOpenRestrictionIsoPullback K j)

instance largeCoefficientOpenPullback_preservesHomology :
    (largeCoefficientPullback K j).PreservesHomology := by infer_instance

noncomputable def largeCoefficientOpenExtensionPullbackIso :
    largeCoefficientOpenExtension K j ⋙ largeCoefficientPullback K j ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft (largeCoefficientOpenExtension K j)
    (largeCoefficientOpenRestrictionIsoPullback K j).symm ≪≫
      (asIso (largeCoefficientOpenExtensionAdjunction K j).unit).symm

theorem largeCoefficientOpenBoundary_pullback_isZero
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    IsZero ((largeCoefficientPullback K j).obj ((largeCoefficientOpenBoundaryFunctor K j).obj M)) :=
  (largeCoefficientOpenBoundary_restrict_isZero K j M).of_iso
    ((largeCoefficientOpenRestrictionIsoPullback K j).symm.app
      ((largeCoefficientOpenBoundaryFunctor K j).obj M))

noncomputable def largeCoefficientOpenPullbackBoundarySequence
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    ShortComplex (SheafOfModules.{u + 1} (largeCoefficientRing X K)) :=
  ShortComplex.mk ((largeCoefficientOpenExtensionPullbackAdjunction K j).counit.app M)
    (cokernel.π ((largeCoefficientOpenExtensionAdjunction K j).counit.app M)) (by
      rw [largeCoefficientOpenExtensionPullbackAdjunction_counit_app, Category.assoc,
        cokernel.condition, comp_zero])

noncomputable def largeCoefficientOpenPullbackBoundarySequenceIso
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    largeCoefficientOpenPullbackBoundarySequence K j M ≅ largeCoefficientOpenBoundarySequence K j M :=
  ShortComplex.isoMk
    ((largeCoefficientOpenExtension K j).mapIso ((largeCoefficientOpenRestrictionIsoPullback K j).symm.app M))
    (Iso.refl _) (Iso.refl _) (by
      change (largeCoefficientOpenExtension K j).map
          ((largeCoefficientOpenRestrictionIsoPullback K j).inv.app M) ≫
          (largeCoefficientOpenExtensionAdjunction K j).counit.app M =
        (largeCoefficientOpenExtensionPullbackAdjunction K j).counit.app M ≫ 𝟙 _
      rw [Category.comp_id, largeCoefficientOpenExtensionPullbackAdjunction_counit_app]) (by
        change 𝟙 _ ≫ cokernel.π _ = cokernel.π _ ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp])

theorem largeCoefficientOpenPullbackBoundarySequence_shortExact
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    (largeCoefficientOpenPullbackBoundarySequence K j M).ShortExact :=
  ShortComplex.shortExact_of_iso (largeCoefficientOpenPullbackBoundarySequenceIso K j M).symm
    (largeCoefficientOpenBoundarySequence_shortExact K j M)

end Ladic
