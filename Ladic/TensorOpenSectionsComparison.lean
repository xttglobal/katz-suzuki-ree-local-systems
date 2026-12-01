/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TensorOpenSectionsSource
public import Ladic.GeometricModuleRestrictionEvaluation
public import Ladic.TensorOpenSectionsNaturality

/-! The Zariski tensor module is the lifted tilde module, including
compatibility with its original restriction maps. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- Tensor sections are the lifted original tilde sections. -/
def affineTensorZariskiSectionsIso (U : (Spec (.of R)).Opens) :
    ((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R M)).val.obj (op U) ≅
      moduleCatULift ((tilde (R := CommRingCat.of R) (ModuleCat.of R M)).val.obj (op U)) :=
  affineTensorZariskiSourceIso R M U ≪≫
    geometricOpenLiftedSectionsIso (X := Spec (.of R))
      (tilde (R := CommRingCat.of R) (ModuleCat.of R M)) U

theorem affineTensorZariskiSectionsIso_down (U : (Spec (.of R)).Opens)
    (x : ((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R M)).val.obj (op U)) :
    ((affineTensorZariskiSectionsIso R M U).hom x).down =
      (geometricOpenSectionsIso (X := Spec (.of R))
        (tilde (R := CommRingCat.of R) (ModuleCat.of R M)) U).hom
        (affineProetaleModuleGeometricSectionsEquiv R M (ProEt.mk U.ι) x).down :=
  (geometricOpenLiftedSectionsIso_down (X := Spec (.of R))
    (tilde (R := CommRingCat.of R) (ModuleCat.of R M)) U
    ((affineTensorZariskiSourceIso R M U).hom x)).trans
      (congrArg (fun z : ringIsoLiftedModule U.topIso
          ((SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
            ((Scheme.Modules.pullback U.ι).obj
              (tilde (R := CommRingCat.of R) (ModuleCat.of R M)))) =>
        (geometricOpenSectionsIso (X := Spec (.of R))
          (tilde (R := CommRingCat.of R) (ModuleCat.of R M)) U).hom z.down)
        (affineTensorZariskiSourceIso_hom_apply R M U x))

/-- The same section comparison in small tensor coordinates. -/
theorem affineTensorZariskiSectionsIso_smallTensor (U : (Spec (.of R)).Opens)
    (x : ((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R M)).val.obj (op U)) :
    ((affineTensorZariskiSectionsIso R M U).hom x).down =
      (geometricOpenSectionsIso (X := Spec (.of R))
        (tilde (R := CommRingCat.of R) (ModuleCat.of R M)) U).hom
        ((tildePullbackTensorSectionsIso (R := CommRingCat.of R) U.ι
          (ModuleCat.of R M)).hom
          (uliftAlgebraTensorEquiv.{u,u+1} R (affineMapSectionAlgebra U.ι) M x).down) :=
  (affineTensorZariskiSectionsIso_down R M U x).trans
    (congrArg (fun z =>
      (geometricOpenSectionsIso (X := Spec (.of R))
        (tilde (R := CommRingCat.of R) (ModuleCat.of R M)) U).hom z)
      (tildePullbackLiftedTensorSectionsEquiv_down
        (R := CommRingCat.of R) U.ι (ModuleCat.of R M) x))

/-- Tensor restriction commutes with lowering the coefficient lift. This
is a purely algebraic statement about the original tensor presheaf. -/
theorem affineTensorZariskiRestriction_smallTensor
    {U V : (Spec (.of R)).Opens} (f : U ⟶ V)
    (x : ((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R M)).val.obj (op V)) :
    (uliftAlgebraTensorEquiv.{u,u+1} R (affineMapSectionAlgebra U.ι) M
      (((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
        (affineProetaleModule R M)).val.map f.op x)).down =
      TensorProduct.map
        (((affineProetaleSmallAlgebraPresheaf R).map
          ((opensToProetale (Spec (.of R))).map f).op).hom.toLinearMap)
        (LinearMap.id : M →ₗ[R] M)
        (uliftAlgebraTensorEquiv.{u,u+1} R (affineMapSectionAlgebra V.ι) M x).down := by
  have hn := proetaleZariskiNativeRestriction_evaluate (Spec (.of R))
    (affineProetaleModule R M) f x
    (fun z => (uliftAlgebraTensorEquiv.{u,u+1} R
      (affineMapSectionAlgebra U.ι) M z).down)
    ((affineProetaleModule R M).val.map
      ((opensToProetale (Spec (.of R))).map f).op x) rfl
  exact hn.trans (affineProetaleModule_uliftTensor_restriction R M
    ((opensToProetale (Spec (.of R))).map f).op x)

/-- The section comparison respects every original open restriction. -/
theorem affineTensorZariskiSectionsIso_naturality
    {U V : (Spec (.of R)).Opens} (f : U ⟶ V)
    (x : ((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R M)).val.obj (op V)) :
    (affineTensorZariskiSectionsIso R M U).hom
        (((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
          (affineProetaleModule R M)).val.map f.op x) =
      ULift.up ((tilde (R := CommRingCat.of R) (ModuleCat.of R M)).presheaf.map f.op
        ((affineTensorZariskiSectionsIso R M V).hom x).down) := by
  apply ULift.ext
  exact (affineTensorZariskiSectionsIso_smallTensor R M U _).trans
    ((congrArg (fun z : (affineMapSectionAlgebra U.ι) ⊗[R] M =>
      (geometricOpenSectionsIso (X := Spec (.of R))
        (tilde (R := CommRingCat.of R) (ModuleCat.of R M)) U).hom
        ((tildePullbackTensorSectionsIso (R := CommRingCat.of R) U.ι
          (ModuleCat.of R M)).hom z))
      (affineTensorZariskiRestriction_smallTensor R M f x)).trans
        ((geometricOpenTildeSections_tensor_naturality_of_map
          (R := CommRingCat.of R) (ModuleCat.of R M) f
          ((affineProetaleSmallAlgebraPresheaf R).map
            ((opensToProetale (Spec (.of R))).map f).op).hom
          (fun _ => rfl)
          (uliftAlgebraTensorEquiv.{u,u+1} R (affineMapSectionAlgebra V.ι) M x).down).trans
          (congrArg
            (fun z => (tilde (R := CommRingCat.of R) (ModuleCat.of R M)).presheaf.map f.op z)
            (affineTensorZariskiSectionsIso_smallTensor R M V x).symm)))

end Ladic
