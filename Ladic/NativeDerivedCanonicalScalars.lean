/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeModuleScalarEndomorphisms
public import Ladic.NativeModuleRightDerivedSections
public import Ladic.RightDerivedAdditive
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

/-! Canonical scalars on right-derived global sections are induced by
the original coefficient endomorphisms. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u t
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) {K : Type t} [CommRing K]
  (k : K →+* Γ(X, ⊤)) (M : SheafOfModules.{u} X.ringCatSheaf)

abbrev nativeDerivedCohomologyScalarModule (i : ℕ) :
    Module K (((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).obj M) :=
  additiveFunctorScalarModule
    ((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i)
    M (nativeModuleEndScalarAction X k M)

theorem nativeDerivedCohomologyScalarModule_smul (i : ℕ) (a : K)
    (x : ((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).obj M) :
    letI := nativeDerivedCohomologyScalarModule X k M i
    a • x = ((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).map
      (nativeModuleEndScalarAction X k M a) x := rfl

def nativeDerivedCohomologyLinearMap {N : SheafOfModules.{u} X.ringCatSheaf}
    (f : M ⟶ N) (i : ℕ) :
    letI := nativeDerivedCohomologyScalarModule X k M i
    letI := nativeDerivedCohomologyScalarModule X k N i
    (((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).obj M) →ₗ[K]
      (((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).obj N) :=
  letI := nativeDerivedCohomologyScalarModule X k M i
  letI := nativeDerivedCohomologyScalarModule X k N i
  { (((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).map f).hom with
    map_smul' a x := additiveFunctorScalarModule_map_smul _
      (nativeModuleEndScalarAction X k M) (nativeModuleEndScalarAction X k N)
      f (nativeModuleEndScalarAction_naturality X k M f) a x }

instance nativeModuleSections_preservesFiniteLimits :
    PreservesFiniteLimits (nativeModuleSectionsFunctor X X.ringCatSheaf ⊤) :=
  preservesFiniteLimits_of_natIso
    (nativeRepresentableCoyonedaSectionsIso X X.ringCatSheaf ⊤)

def nativeDerivedZeroSectionsLinearEquiv :
    letI := nativeDerivedCohomologyScalarModule X k M 0
    letI := Module.compHom (M.val.obj (op (⊤ : X.Opens))) k
    (((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived 0).obj M) ≃ₗ[K]
      M.val.obj (op (⊤ : X.Opens)) := by
  letI := nativeDerivedCohomologyScalarModule X k M 0
  letI := Module.compHom (M.val.obj (op (⊤ : X.Opens))) k
  let F := nativeModuleSectionsFunctor X X.ringCatSheaf ⊤
  let e := F.rightDerivedZeroIsoSelf.app M
  refine { e.addCommGroupIsoToAddEquiv with map_smul' := ?_ }
  intro a x
  change e.hom (F.rightDerived 0 |>.map (nativeModuleEndScalarAction X k M a) x) =
    k a • (show M.val.obj (op (⊤ : X.Opens)) from e.hom x)
  calc
    _ = F.map (nativeModuleEndScalarAction X k M a) (e.hom x) :=
      ConcreteCategory.congr_hom (F.rightDerivedZeroIsoSelf.hom.naturality
        (nativeModuleEndScalarAction X k M a)) x
    _ = k a • (show M.val.obj (op (⊤ : X.Opens)) from e.hom x) := by
      change structuralConstantSection X k ⊤ a •
        (show M.val.obj (op (⊤ : X.Opens)) from e.hom x) = _
      rw [structuralConstantSection_top]

end Ladic
