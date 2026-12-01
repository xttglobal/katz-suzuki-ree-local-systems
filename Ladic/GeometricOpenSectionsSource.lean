/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricModuleSectionIso
public import Ladic.GeometricProetaleModuleComparison
public import Ladic.GeometricOpenSectionsLift

/-! Factor the source module through named section modules, avoiding a
definitional comparison through the entire geometric copy presheaf. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The geometric sheaf's section module has its declared ULift-module
structure, through the generic copy-object isomorphism. -/
def geometricProetaleModuleSectionIso (U : (Spec (.of R)).ProEtᵒᵖ) :
    (geometricProetaleModule R M).val.obj U ≅ geometricProetaleSectionModule R M U :=
  geometricModuleCopyPresheafObjIso (affineProetaleModule R M).val
    (geometricProetaleSectionModule R M) (affineProetaleGeometricSectionIso R M) U

/-- At a single named pointwise module, the two scalar descriptions have
the same action on elements. No restriction map is unfolded. -/
def geometricOpenLiftedSourceIso (U : (Spec (.of R)).Opens) :
    (ModuleCat.restrictScalars
      ((proetaleZariskiNativeCoefficientMap (Spec (.of R))).app (op U))).obj
        (geometricProetaleSectionModule R M (op (ProEt.mk U.ι))) ≅
      ringIsoLiftedModule U.topIso
        ((SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
          ((Scheme.Modules.pullback U.ι).obj (tilde (ModuleCat.of R M)))) :=
  LinearEquiv.toModuleIso
    (X₁ := (ModuleCat.restrictScalars
      ((proetaleZariskiNativeCoefficientMap (Spec (.of R))).app (op U))).obj
        (geometricProetaleSectionModule R M (op (ProEt.mk U.ι))))
    (X₂ := ringIsoLiftedModule U.topIso
      ((SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback U.ι).obj (tilde (ModuleCat.of R M)))))
    { toAddEquiv := AddEquiv.refl _
      map_smul' := fun _ _ => rfl }

/-- Zariski sections, factored through the pointwise geometric module
before applying the open-section comparison. -/
def affineGeometricZariskiSourceIso (U : (Spec (.of R)).Opens) :
    ((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (geometricProetaleModule R M)).val.obj (op U) ≅
      ringIsoLiftedModule U.topIso
        ((SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
          ((Scheme.Modules.pullback U.ι).obj (tilde (ModuleCat.of R M)))) :=
  proetaleZariskiNativeModuleSectionIso (Spec (.of R)) (geometricProetaleModule R M) U ≪≫
    (ModuleCat.restrictScalars
      ((proetaleZariskiNativeCoefficientMap (Spec (.of R))).app (op U))).mapIso
        (geometricProetaleModuleSectionIso R M (op (ProEt.mk U.ι))) ≪≫
      geometricOpenLiftedSourceIso R M U

@[simp] theorem affineGeometricZariskiSourceIso_hom_apply (U : (Spec (.of R)).Opens)
    (x : ((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (geometricProetaleModule R M)).val.obj (op U)) :
    (affineGeometricZariskiSourceIso R M U).hom x = x := rfl

end Ladic
