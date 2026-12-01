/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricOpenSectionsSource
public import Ladic.GeometricOpenSectionsLifted

/-! Open sections of the tensor module. The geometric coordinates are
used pointwise; no copied geometric restriction is used. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

/-- Change coordinates after coefficient restriction. -/
def nativeRestrictedSectionIso (X : Scheme.{u})
    (N : SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)))
    (U : X.Opens)
    (B : ModuleCat.{v} ((largeProetaleStructureRing X).obj.obj (op (ProEt.mk U.ι))))
    (e : N.val.obj (op (ProEt.mk U.ι)) ≅ B)
    (P : ModuleCat.{v} (X.ringCatSheaf.obj.obj (op U)))
    (j : (ModuleCat.restrictScalars
      ((proetaleZariskiNativeCoefficientMap X).app (op U))).obj B ≅ P) :
    ((proetaleZariskiNativeModuleRestriction X).obj N).val.obj (op U) ≅ P :=
  proetaleZariskiNativeModuleSectionIso X N U ≪≫
    (ModuleCat.restrictScalars
      ((proetaleZariskiNativeCoefficientMap X).app (op U))).mapIso e ≪≫ j

theorem nativeRestrictedSectionIso_hom_apply (X : Scheme.{u})
    (N : SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)))
    (U : X.Opens)
    (B : ModuleCat.{v} ((largeProetaleStructureRing X).obj.obj (op (ProEt.mk U.ι))))
    (e : N.val.obj (op (ProEt.mk U.ι)) ≅ B)
    (P : ModuleCat.{v} (X.ringCatSheaf.obj.obj (op U)))
    (j : (ModuleCat.restrictScalars
      ((proetaleZariskiNativeCoefficientMap X).app (op U))).obj B ≅ P)
    (x : ((proetaleZariskiNativeModuleRestriction X).obj N).val.obj (op U)) :
    (nativeRestrictedSectionIso X N U B e P j).hom x = j.hom (e.hom x) := rfl

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The tensor-section source, with its structural action. -/
def affineTensorZariskiSourceIso (U : (Spec (.of R)).Opens) :
    ((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R M)).val.obj (op U) ≅
      ringIsoLiftedModule U.topIso
        ((SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
          ((Scheme.Modules.pullback U.ι).obj
            (tilde (R := CommRingCat.of R) (ModuleCat.of R M)))) :=
  nativeRestrictedSectionIso (Spec (.of R)) (affineProetaleModule R M) U
    (geometricProetaleSectionModule R M (op (ProEt.mk U.ι)))
    (affineProetaleGeometricSectionIso R M (op (ProEt.mk U.ι)))
    _ (geometricOpenLiftedSourceIso R M U)

/-- The auxiliary pointwise scalar comparison is the identity on sections. -/
theorem geometricOpenLiftedSourceIso_hom_apply (U : (Spec (.of R)).Opens)
    (x : geometricProetaleSectionModule R M (op (ProEt.mk U.ι))) :
    (geometricOpenLiftedSourceIso R M U).hom x = x := rfl

/-- The forward coordinate map is the verified tensor comparison. -/
theorem affineTensorZariskiSourceIso_hom_apply (U : (Spec (.of R)).Opens)
    (x : ((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R M)).val.obj (op U)) :
    (affineTensorZariskiSourceIso R M U).hom x =
      affineProetaleModuleGeometricSectionsEquiv R M (ProEt.mk U.ι) x :=
  (nativeRestrictedSectionIso_hom_apply (Spec (.of R)) (affineProetaleModule R M) U
    (geometricProetaleSectionModule R M (op (ProEt.mk U.ι)))
    (affineProetaleGeometricSectionIso R M (op (ProEt.mk U.ι)))
    _ (geometricOpenLiftedSourceIso R M U) x).trans
      (geometricOpenLiftedSourceIso_hom_apply R M U _)

end Ladic
