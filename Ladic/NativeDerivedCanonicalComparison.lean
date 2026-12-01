/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtInjectiveResolutionNaturality
public import Ladic.NativeDerivedCanonicalScalars
public import Ladic.NativeRepresentedCanonicalScalars

/-! The right-derived comparison is natural and linear for the canonical
scalar action induced by original coefficient maps. -/
@[expose] public noncomputable section
universe u t v w
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  AlgebraicGeometry.Scheme Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
private theorem additiveNatTrans_apply_naturality
    {C : Type v} [Category.{w} C] {F G : C ⥤ AddCommGrpCat.{u}}
    (α : F ⟶ G) {M N : C} (f : M ⟶ N) (x : F.obj M) :
    α.app N (F.map f x) = G.map f (α.app M x) :=
  ConcreteCategory.congr_hom (α.naturality f) x

private theorem extRightDerivedIso_apply_naturality
    {C : Type v} [Category.{w} C] [Abelian C] [HasExt.{t} C]
    [HasInjectiveResolutions C] {A : C} {F : C ⥤ AddCommGrpCat.{w}} [F.Additive]
    (e : preadditiveCoyoneda.obj (op A) ≅ F) {M N : C} (f : M ⟶ N) (i : ℕ)
    (x : Ext.{t} A M i) :
    ((extRightDerivedCoyonedaAddEquiv A N i).trans
      ((rightDerivedNatIso _ e i).app N).addCommGroupIsoToAddEquiv)
        (x.comp (Ext.mk₀ f) (add_zero i)) =
      (F.rightDerived i).map f
        (((extRightDerivedCoyonedaAddEquiv A M i).trans
          ((rightDerivedNatIso _ e i).app M).addCommGroupIsoToAddEquiv) x) := by
  let τ := rightDerivedNatIso _ e i
  change τ.hom.app N (extRightDerivedCoyonedaAddEquiv A N i
    (x.comp (Ext.mk₀ f) (add_zero i))) =
    (F.rightDerived i).map f (τ.hom.app M (extRightDerivedCoyonedaAddEquiv A M i x))
  rw [extRightDerivedCoyonedaAddEquiv_naturality]
  exact additiveNatTrans_apply_naturality τ.hom f
    (extRightDerivedCoyonedaAddEquiv A M i x)

variable (X : Scheme.{u}) {K : Type t} [CommRing K] (k : K →+* Γ(X, ⊤))

def nativeExtDerivedSectionsAddEquiv (M : SheafOfModules.{u} X.ringCatSheaf) (i : ℕ) :
    Ext.{u} ((nativeFreeRepresentableFunctor X X.ringCatSheaf).obj ⊤) M i ≃+
      (((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).obj M) :=
  (extRightDerivedCoyonedaAddEquiv
    ((nativeFreeRepresentableFunctor X X.ringCatSheaf).obj ⊤) M i).trans <|
      ((rightDerivedNatIso _ (nativeRepresentableCoyonedaSectionsIso X X.ringCatSheaf ⊤) i).app M).addCommGroupIsoToAddEquiv

theorem nativeExtDerivedSectionsAddEquiv_naturality
    {M N : SheafOfModules.{u} X.ringCatSheaf} (f : M ⟶ N) (i : ℕ)
    (x : Ext.{u} ((nativeFreeRepresentableFunctor X X.ringCatSheaf).obj ⊤) M i) :
    nativeExtDerivedSectionsAddEquiv X N i (x.comp (Ext.mk₀ f) (add_zero i)) =
      ((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).map f
        (nativeExtDerivedSectionsAddEquiv X M i x) :=
  extRightDerivedIso_apply_naturality
    (nativeRepresentableCoyonedaSectionsIso X X.ringCatSheaf ⊤) f i x

def nativeExtDerivedSectionsCanonicalLinearEquiv (M : SheafOfModules.{u} X.ringCatSheaf)
    (i : ℕ) :
    letI := nativeRepresentedCohomologyScalarModule X k M ⊤ i
    letI := nativeDerivedCohomologyScalarModule X k M i
    Ext.{u} ((nativeFreeRepresentableFunctor X X.ringCatSheaf).obj ⊤) M i ≃ₗ[K]
      (((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).obj M) :=
  letI := nativeRepresentedCohomologyScalarModule X k M ⊤ i
  letI := nativeDerivedCohomologyScalarModule X k M i
  { nativeExtDerivedSectionsAddEquiv X M i with
    map_smul' a x := nativeExtDerivedSectionsAddEquiv_naturality X
      (nativeModuleEndScalarAction X k M a) i x }

def nativeModuleRightDerivedCanonicalLinearEquiv (M : SheafOfModules.{u} X.ringCatSheaf)
    (i : ℕ) :
    letI := nativeModuleCohomologyModule X k M i
    letI := nativeDerivedCohomologyScalarModule X k M i
    nativeModuleCohomology X M i ≃ₗ[K]
      (((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).obj M) :=
  (nativeRepresentedGlobalCanonicalLinearEquiv X k M i).symm.trans
    (nativeExtDerivedSectionsCanonicalLinearEquiv X k M i)

theorem nativeModuleRightDerivedCanonicalLinearEquiv_toAddEquiv
    (M : SheafOfModules.{u} X.ringCatSheaf) (i : ℕ) :
    letI := nativeModuleCohomologyModule X k M i
    letI := nativeDerivedCohomologyScalarModule X k M i
    (nativeModuleRightDerivedCanonicalLinearEquiv X k M i).toAddEquiv =
      nativeModuleRightDerivedSectionsAddEquiv X X.ringCatSheaf M i := by
  letI := nativeModuleCohomologyModule X k M i
  letI := nativeDerivedCohomologyScalarModule X k M i
  ext x
  rfl

theorem nativeRepresentedGlobalCanonicalLinearEquiv_naturality
    {M N : SheafOfModules.{u} X.ringCatSheaf} (f : M ⟶ N) (i : ℕ)
    (x : Ext.{u} ((nativeFreeRepresentableFunctor X X.ringCatSheaf).obj ⊤) M i) :
    nativeRepresentedGlobalCanonicalLinearEquiv X k N i
        (x.comp (Ext.mk₀ f) (add_zero i)) =
      Sheaf.H.map ((SheafOfModules.toSheaf X.ringCatSheaf).map f) i
        (nativeRepresentedGlobalCanonicalLinearEquiv X k M i x) := by
  let hT : IsTerminal (⊤ : X.Opens) :=
    IsTerminal.ofUniqueHom (fun U => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  change sheafCohomologyTerminalEquiv (Opens.grothendieckTopology X) hT _ i
    (nativeRepresentableCohomologyComparison X X.ringCatSheaf ⊤ N i
      (x.comp (Ext.mk₀ f) (add_zero i))) = _
  rw [nativeRepresentableCohomologyComparison_postcomp, Ext.mapExactFunctor_mk₀]
  exact sheafCohomologyTerminalEquiv_naturality (Opens.grothendieckTopology X) hT
    ((SheafOfModules.toSheaf X.ringCatSheaf).map f) i _

theorem nativeModuleRightDerivedCanonicalLinearEquiv_naturality
    {M N : SheafOfModules.{u} X.ringCatSheaf} (f : M ⟶ N) (i : ℕ)
    (x : nativeModuleCohomology X M i) :
    nativeModuleRightDerivedCanonicalLinearEquiv X k N i
        (Sheaf.H.map ((SheafOfModules.toSheaf X.ringCatSheaf).map f) i x) =
      ((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).map f
        (nativeModuleRightDerivedCanonicalLinearEquiv X k M i x) := by
  obtain ⟨y, rfl⟩ := (nativeRepresentedGlobalCanonicalLinearEquiv X k M i).surjective x
  rw [← nativeRepresentedGlobalCanonicalLinearEquiv_naturality X k f i y]
  change nativeExtDerivedSectionsAddEquiv X N i
    ((nativeRepresentedGlobalCanonicalLinearEquiv X k N i).symm
      (nativeRepresentedGlobalCanonicalLinearEquiv X k N i
        (y.comp (Ext.mk₀ f) (add_zero i)))) =
    ((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived i).map f
      (nativeExtDerivedSectionsAddEquiv X M i
        ((nativeRepresentedGlobalCanonicalLinearEquiv X k M i).symm
          (nativeRepresentedGlobalCanonicalLinearEquiv X k M i y)))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact nativeExtDerivedSectionsAddEquiv_naturality X f i y

end Ladic
