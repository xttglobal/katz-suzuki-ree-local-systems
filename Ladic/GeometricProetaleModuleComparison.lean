/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleComparisonNaturality
public import Ladic.GeometricProetaleModuleComparisonTransport

/-! Geometric pullback sections on the pro-etale site of Spec R. The
structural presheaf is built through its canonical tensor comparison, and
its restrictions are proved equal to the geometric maps. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The module of lifted global sections of geometric pullback. -/
def geometricProetaleSectionModule (U : (Spec (.of R)).ProEtᵒᵖ) :
    ModuleCat.{u+1} ((largeProetaleStructureRing (Spec (.of R))).obj.obj U) := by
  letI := affineProetaleGeometricSectionsModule R M U.unop
  exact ModuleCat.of _ (ULift.{u+1}
    ((SheafOfModules.evaluation U.unop.left.ringCatSheaf (op ⊤)).obj
      ((Scheme.Modules.pullback U.unop.hom).obj (tilde (ModuleCat.of R M)))))

def affineProetaleGeometricSectionIso (U : (Spec (.of R)).ProEtᵒᵖ) :
    (affineProetaleModule R M).val.obj U ≅ geometricProetaleSectionModule R M U :=
  (affineProetaleModuleGeometricSectionsEquiv R M U.unop).toModuleIso

/-- The algebra restriction agrees with the coefficient map in geometric
comparison, including its structural commutative triangle. -/
theorem affineProetaleSectionAlgebraMap_eq
    {U V : (Spec (.of R)).ProEtᵒᵖ} (f : U ⟶ V) :
    ((affineProetaleSmallAlgebraPresheaf R).map f).hom =
      affineMapSectionAlgebraMapOver f.unop.left U.unop.hom V.unop.hom f.unop.w := by
  ext a
  exact (affineMapSectionAlgebraMapOver_apply
    f.unop.left U.unop.hom V.unop.hom f.unop.w a).symm

/-- The tensor restriction is the tensor map of the coefficient
homomorphism appearing in geometric naturality. -/
theorem affineProetaleModule_map_eq_geometricTensorMap
    {U V : (Spec (.of R)).ProEtᵒᵖ} (f : U ⟶ V)
    (x : (affineProetaleModule R M).val.obj U) :
    (affineProetaleModule R M).val.map f x =
      TensorProduct.map
        (uliftCoefficientAlgHom.{u,u+1}
          (affineMapSectionAlgebraMapOver
            f.unop.left U.unop.hom V.unop.hom f.unop.w)).toLinearMap LinearMap.id x := by
  change TensorProduct.map
      (uliftCoefficientAlgHom.{u,u+1}
        ((affineProetaleSmallAlgebraPresheaf R).map f).hom).toLinearMap LinearMap.id x = _
  exact congrArg
    (fun a : (affineProetaleSmallAlgebraPresheaf R).obj U →ₐ[R]
        (affineProetaleSmallAlgebraPresheaf R).obj V =>
      TensorProduct.map (uliftCoefficientAlgHom.{u,u+1} a).toLinearMap
        (LinearMap.id : M →ₗ[R] M) x)
    (affineProetaleSectionAlgebraMap_eq R f)

/-- The canonical pointwise comparison commutes with the geometric
restriction map, rather than with a stipulated replacement. -/
theorem affineProetaleGeometricSections_naturality
    {U V : (Spec (.of R)).ProEtᵒᵖ} (f : U ⟶ V)
    (x : (affineProetaleModule R M).val.obj U) :
    affineProetaleModuleGeometricSectionsEquiv R M V.unop
        ((affineProetaleModule R M).val.map f x) =
      ULift.up (geometricPullbackSectionsRestrictionOver
        f.unop.left U.unop.hom V.unop.hom f.unop.w (ModuleCat.of R M)
        (affineProetaleModuleGeometricSectionsEquiv R M U.unop x).down) := by
  exact (congrArg (tildePullbackLiftedTensorSectionsEquiv V.unop.hom (ModuleCat.of R M))
    (affineProetaleModule_map_eq_geometricTensorMap R M f x)).trans
      (tildePullbackLiftedTensorSectionsEquiv_naturalityOver
        f.unop.left U.unop.hom V.unop.hom f.unop.w (ModuleCat.of R M) x)

/-- Geometric sections as a structural module presheaf. -/
def geometricProetaleModulePresheaf :
    PresheafOfModules.{u+1}
      (frameCoefficientRing (largeProetaleStructureRing (Spec (.of R)))).obj :=
  geometricModuleCopyPresheaf (affineProetaleModule R M).val
    (geometricProetaleSectionModule R M) (affineProetaleGeometricSectionIso R M)

/-- The presheaf map is exactly the lifted geometric pullback restriction. -/
theorem geometricProetaleModulePresheaf_map
    {U V : (Spec (.of R)).ProEtᵒᵖ} (f : U ⟶ V)
    (x : geometricProetaleSectionModule R M U) :
    (geometricProetaleModulePresheaf R M).map f x =
      ULift.up (geometricPullbackSectionsRestrictionOver
        f.unop.left U.unop.hom V.unop.hom f.unop.w (ModuleCat.of R M) x.down) := by
  let e := affineProetaleModuleGeometricSectionsEquiv R M U.unop
  exact (affineProetaleGeometricSections_naturality R M f (e.symm x)).trans
    (congrArg (fun z => ULift.up (geometricPullbackSectionsRestrictionOver
      f.unop.left U.unop.hom V.unop.hom f.unop.w (ModuleCat.of R M) z))
        (congrArg ULift.down (e.apply_symm_apply x)))

/-- Geometric pullback sections satisfy pro-etale descent for every finite
projective module on the affine base. -/
def geometricProetaleModule :
    SheafOfModules.{u+1} (frameCoefficientRing (largeProetaleStructureRing (Spec (.of R)))) where
  val := geometricProetaleModulePresheaf R M
  isSheaf := geometricModuleCopyPresheaf_isSheaf (affineProetaleModule R M).val
    (geometricProetaleSectionModule R M) (affineProetaleGeometricSectionIso R M)
    (ProEt.topology (Spec (.of R))) (affineProetaleModule R M).isSheaf

/-- The canonical tensor/geometric comparison is an isomorphism of
structural module sheaves on the pro-etale site. -/
def affineProetaleModuleGeometricIso :
    affineProetaleModule R M ≅ geometricProetaleModule R M :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (geometricModuleCopyPresheafIso (affineProetaleModule R M).val
      (geometricProetaleSectionModule R M) (affineProetaleGeometricSectionIso R M))

end Ladic
