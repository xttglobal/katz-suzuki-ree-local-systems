/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.TildePullbackSectionsComparison
public import Ladic.TildePullbackFiniteFreeSections
public import Ladic.ScalarExtensionTensorComparison

/-! The canonical sections comparison is an isomorphism on the rank-one free
module. Its normalization is proved using the adjunction and the element 1. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped ChangeOfRings

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

/-- Transposing the canonical comparison after a geometric map gives that map's
geometric adjoint. -/
theorem tildePullbackSectionsComparison_comp_homEquiv (M : ModuleCat.{u} R)
    (N : X.Modules) (d : (Scheme.Modules.pullback f).obj (tilde M) ⟶ N) :
    (ModuleCat.extendRestrictScalarsAdj.{u,u,u} (affineMapSectionRingHom f)).homEquiv _ _
      ((tildePullbackSectionsComparison f).app M ≫
        (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).map d) =
      (tildePullbackSectionsAdjunction f).homEquiv _ _ d := by
  let a := ModuleCat.extendRestrictScalarsAdj.{u,u,u} (affineMapSectionRingHom f)
  let E := SheafOfModules.evaluation X.ringCatSheaf (op ⊤)
  exact (a.homEquiv_naturality_right ((tildePullbackSectionsComparison f).app M)
    (E.map d)).trans
      ((congrArg (fun k => k ≫ (ModuleCat.restrictScalars
        (affineMapSectionRingHom f)).map (E.map d))
        (tildePullbackSectionsComparison_homEquiv f M)))

/-- The tilde adjunction unit sends the scalar 1 to the unit section. -/
theorem tildeAdjunction_unit_self_one (R : CommRingCat.{u}) :
    (tilde.adjunction (R := R)).unit.app (ModuleCat.of R R) (1 : R) =
      (1 : Γ(Spec R, ⊤)) := by
  change algebraMap R Γ(Spec R, ⊤) 1 = 1
  exact map_one _

/-- The canonical geometric pullback comparison for the structural line. -/
def tildePullbackSelfUnitIso :
    (Scheme.Modules.pullback f).obj (tilde (ModuleCat.of R R)) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  letI : (TopologicalSpace.Opens.map f.base).Final := schemeOpensMap_final f
  letI : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (F := TopologicalSpace.Opens.map f.base)
      (S := (Spec R).ringCatSheaf) (R := X.ringCatSheaf) f.toRingCatSheafHom) :=
    inferInstance
  exact (Scheme.Modules.pullback f).mapIso (tildeSelf (R := R)) ≪≫
    asIso (SheafOfModules.pullbackObjUnitToUnit
      (F := TopologicalSpace.Opens.map f.base)
      (S := (Spec R).ringCatSheaf) (R := X.ringCatSheaf) f.toRingCatSheafHom)

/-- The geometric adjoint of the structural-line comparison sends 1 to 1.
This is the normalization needed for the canonical tensor map. -/
theorem tildePullbackSelfUnitIso_adjoint_one :
    (tildePullbackSectionsAdjunction f).homEquiv _ _
      (tildePullbackSelfUnitIso f).hom (1 : R) = (1 : Γ(X, ⊤)) := by
  have hd : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (tildePullbackSelfUnitIso f).hom =
      (tildeSelf (R := R)).hom ≫
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    exact ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left
      (tildeSelf (R := R)).hom
      (SheafOfModules.pullbackObjUnitToUnit
        (F := TopologicalSpace.Opens.map f.base)
        (S := (Spec R).ringCatSheaf) (R := X.ringCatSheaf) f.toRingCatSheafHom)).trans
      (congrArg (fun k => (tildeSelf (R := R)).hom ≫ k)
        (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
          (F := TopologicalSpace.Opens.map f.base)
          (S := (Spec R).ringCatSheaf) (R := X.ringCatSheaf) f.toRingCatSheafHom))
  let M := ModuleCat.of R R
  let N := SheafOfModules.unit X.ringCatSheaf
  let d := (tildePullbackSelfUnitIso f).hom
  let a := tilde.adjunction (R := R)
  let b := Scheme.Modules.pullbackPushforwardAdjunction f
  have hc : (a.comp b).homEquiv M N d =
      a.homEquiv M ((Scheme.Modules.pushforward f).obj N)
        (b.homEquiv (tilde M) N d) :=
    congrArg (fun e => e M N d) (Adjunction.comp_homEquiv a b)
  have ht : (tildePullbackSectionsAdjunction f).homEquiv M N d =
      a.homEquiv M ((Scheme.Modules.pushforward f).obj N)
        ((tildeSelf (R := R)).hom ≫
          SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
        (affinePushforwardSectionsIso f).hom.app N :=
    (Adjunction.homEquiv_ofNatIsoRight_apply (a.comp b)
      (affinePushforwardSectionsIso f) d).trans
      ((congrArg (fun k => k ≫ (affinePushforwardSectionsIso f).hom.app N) hc).trans
        (congrArg (fun k => a.homEquiv M ((Scheme.Modules.pushforward f).obj N) k ≫
          (affinePushforwardSectionsIso f).hom.app N) hd))
  calc
    _ = (a.homEquiv M ((Scheme.Modules.pushforward f).obj N)
        ((tildeSelf (R := R)).hom ≫
          SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
        (affinePushforwardSectionsIso f).hom.app N) (1 : R) :=
      congrArg (fun k => k (1 : R)) ht
    _ = f.appTop (a.unit.app M (1 : R)) := rfl
    _ = 1 := (congrArg (fun z : Γ(Spec R, ⊤) => f.appTop z)
      (tildeAdjunction_unit_self_one R)).trans f.appTop.hom.map_one

/-- Scalar extension of the rank-one module, using the tensor comparison and
the tensor right-unitor. -/
def affineSectionScalarSelfIso :
    (ModuleCat.extendScalars (affineMapSectionRingHom f)).obj (ModuleCat.of R R) ≅
      ModuleCat.of Γ(X, ⊤) Γ(X, ⊤) := by
  letI : Algebra R Γ(X, ⊤) := (affineMapSectionRingHom f).toAlgebra
  exact (scalarExtensionTensorIso R Γ(X, ⊤) (ModuleCat.of R R)).symm ≪≫
    (AlgebraTensorModule.rid R Γ(X, ⊤) Γ(X, ⊤)).toModuleIso

private theorem affineSectionScalarSelfIso_adjoint_one :
    (ModuleCat.extendRestrictScalarsAdj.{u,u,u} (affineMapSectionRingHom f)).homEquiv _ _
      (affineSectionScalarSelfIso f).hom (1 : R) = (1 : Γ(X, ⊤)) := by
  letI : Algebra R Γ(X, ⊤) := (affineMapSectionRingHom f).toAlgebra
  let e := scalarExtensionTensorIso R Γ(X, ⊤) (ModuleCat.of R R)
  have he : e.inv (e.hom ((1 : Γ(X, ⊤)) ⊗ₜ[R] (1 : R))) =
      (1 : Γ(X, ⊤)) ⊗ₜ[R] (1 : R) :=
    e.toLinearEquiv.symm_apply_apply _
  change AlgebraTensorModule.rid R Γ(X, ⊤) Γ(X, ⊤)
    (e.inv ((1 : Γ(X, ⊤)) ⊗ₜ[R, affineMapSectionRingHom f] (1 : R))) = 1
  have ht : e.hom ((1 : Γ(X, ⊤)) ⊗ₜ[R] (1 : R)) =
      (1 : Γ(X, ⊤)) ⊗ₜ[R, affineMapSectionRingHom f] (1 : R) := rfl
  exact (congrArg (AlgebraTensorModule.rid R Γ(X, ⊤) Γ(X, ⊤))
    ((congrArg (fun z => e.inv z) ht.symm).trans he)).trans (by simp)

/-- The canonical comparison agrees with the scalar right-unitor after the
canonical geometric structural-line identification. -/
theorem tildePullbackSectionsComparison_self :
    (tildePullbackSectionsComparison f).app (ModuleCat.of R R) ≫
        (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).map
          (tildePullbackSelfUnitIso f).hom =
      (affineSectionScalarSelfIso f).hom := by
  apply ((ModuleCat.extendRestrictScalarsAdj.{u,u,u}
    (affineMapSectionRingHom f)).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact (congrArg (fun k => k (1 : R))
    (tildePullbackSectionsComparison_comp_homEquiv f (ModuleCat.of R R)
      (SheafOfModules.unit X.ringCatSheaf) (tildePullbackSelfUnitIso f).hom)).trans
        ((tildePullbackSelfUnitIso_adjoint_one f).trans
          (affineSectionScalarSelfIso_adjoint_one f).symm)

/-- Rank-one isomorphism for the canonical comparison. -/
theorem tildePullbackSectionsComparison_self_isIso :
    IsIso ((tildePullbackSectionsComparison f).app (ModuleCat.of R R)) := by
  haveI : IsIso ((tildePullbackSectionsComparison f).app (ModuleCat.of R R) ≫
      (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).map
        (tildePullbackSelfUnitIso f).hom) := by
    rw [tildePullbackSectionsComparison_self]
    infer_instance
  exact (isIso_comp_right_iff _
    ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).map
      (tildePullbackSelfUnitIso f).hom)).mp inferInstance

end Ladic
