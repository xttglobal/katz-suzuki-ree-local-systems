/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoveringModuleNativeUnitDeckCovariance
public import Ladic.CoveringCoefficientLift
public import Ladic.CoefficientCharacter

/-! Universe enlargement preserves deck and coefficient scalar maps.
Together with geometric unit-forward covariance this identifies the maps on
direct image, before any cohomology functor is applied. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {X : Scheme.{u}} (L : Type u) [CommRing L]
  [TopologicalSpace L] [IsTopologicalRing L] (U : X.ProEt)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def coveringLiftNativeUnitIso :
    liftCoefficientModule (coveringModule (coefficientRing X L) U) ≅
      (largeCoefficientPushforward L U.hom).obj
        (SheafOfModules.unit (largeCoefficientRing U.left L)) :=
  coveringCoefficientLiftIso U ≪≫ coveringModuleGeometricIso U (ULift.{u+1} L)

theorem coveringCoefficientLiftIso_deck (f : U ⟶ U) :
    (coefficientModuleLiftFunctor X L).map (coveringMap (coefficientRing X L) U f) ≫
      (coveringCoefficientLiftIso U).hom =
    (coveringCoefficientLiftIso U).hom ≫ coveringMap (largeCoefficientRing X L) U f := by
  ext V s
  rfl

theorem coveringCoefficientLiftIso_scalar (c : L) :
    (coefficientModuleLiftFunctor X L).map
        (coefficientScalar (coveringModule (coefficientRing X L) U) c) ≫
      (coveringCoefficientLiftIso U).hom =
    (coveringCoefficientLiftIso U).hom ≫
      coefficientScalar (coveringModule (largeCoefficientRing X L) U) (ULift.up c) := by
  ext V s
  rfl

theorem coveringLiftNativeUnitIso_deck (f : U ⟶ U) :
    (coefficientModuleLiftFunctor X L).map (coveringMap (coefficientRing X L) U f) ≫
      (coveringLiftNativeUnitIso L U).hom =
    (coveringLiftNativeUnitIso L U).hom ≫
      coefficientUnitCompositeForward L f.left U.hom U.hom f.w := by
  change _ ≫ ((coveringCoefficientLiftIso U).hom ≫
      (coveringModuleGeometricIso U (ULift.{u+1} L)).hom) =
    ((coveringCoefficientLiftIso U).hom ≫
      (coveringModuleGeometricIso U (ULift.{u+1} L)).hom) ≫ _
  rw [← Category.assoc, coveringCoefficientLiftIso_deck, Category.assoc,
    coveringModuleGeometricIso_nativeUnitDeck, ← Category.assoc]

theorem coveringLiftNativeUnitIso_scalar (c : L) :
    (coefficientModuleLiftFunctor X L).map
        (coefficientScalar (coveringModule (coefficientRing X L) U) c) ≫
      (coveringLiftNativeUnitIso L U).hom =
    (coveringLiftNativeUnitIso L U).hom ≫
      coefficientScalar ((largeCoefficientPushforward L U.hom).obj
        (SheafOfModules.unit (largeCoefficientRing U.left L))) (ULift.up c) := by
  change _ ≫ ((coveringCoefficientLiftIso U).hom ≫
      (coveringModuleGeometricIso U (ULift.{u+1} L)).hom) =
    ((coveringCoefficientLiftIso U).hom ≫
      (coveringModuleGeometricIso U (ULift.{u+1} L)).hom) ≫ _
  rw [← Category.assoc, coveringCoefficientLiftIso_scalar, Category.assoc,
    coefficientScalar_naturality, ← Category.assoc]
  rfl

end Ladic
