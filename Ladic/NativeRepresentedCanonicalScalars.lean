/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeModuleScalarEndomorphisms
public import Ladic.NativeModuleHigherComparison

/-! The all-degree represented Ext comparison respects the original
canonical constant-field action on both independent cohomology groups. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  AlgebraicGeometry.Scheme Opposite
universe u t
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) {K : Type t} [CommRing K]
  (k : K →+* Γ(X, ⊤)) (M : SheafOfModules.{u} X.ringCatSheaf)

abbrev nativeRepresentedCohomologyScalarModule (U : X.Opens) (i : ℕ) :
    Module K (Ext.{u} ((nativeFreeRepresentableFunctor X X.ringCatSheaf).obj U) M i) :=
  additiveFunctorScalarModule
    (extFunctorObj ((nativeFreeRepresentableFunctor X X.ringCatSheaf).obj U) i)
    M (nativeModuleEndScalarAction X k M)

theorem nativeRepresentableComparison_smul (U : X.Opens) (i : ℕ) (a : K)
    (x : Ext.{u} ((nativeFreeRepresentableFunctor X X.ringCatSheaf).obj U) M i) :
    letI := nativeRepresentedCohomologyScalarModule X k M U i
    letI := sheafCohomologyCoefficientModule (nativeModuleAbelianSheaf X M)
      (nativeModuleScalarAction X k M) i U
    nativeRepresentableCohomologyComparison X X.ringCatSheaf U M i (a • x) =
      a • nativeRepresentableCohomologyComparison X X.ringCatSheaf U M i x := by
  change nativeRepresentableCohomologyComparison X X.ringCatSheaf U M i
    (x.comp (Ext.mk₀ (nativeModuleEndScalarAction X k M a)) (add_zero i)) =
      (nativeRepresentableCohomologyComparison X X.ringCatSheaf U M i x).comp
        (Ext.mk₀ (nativeModuleScalarAction X k M a)) (add_zero i)
  rw [← nativeModuleEndScalarAction_forget X k M a, ← Ext.mapExactFunctor_mk₀]
  exact nativeRepresentableCohomologyComparison_postcomp X X.ringCatSheaf U x
    (Ext.mk₀ (nativeModuleEndScalarAction X k M a)) (add_zero i)

def nativeRepresentableCanonicalLinearEquiv (U : X.Opens) (i : ℕ) :
    letI := nativeRepresentedCohomologyScalarModule X k M U i
    letI := sheafCohomologyCoefficientModule (nativeModuleAbelianSheaf X M)
      (nativeModuleScalarAction X k M) i U
    Ext.{u} ((nativeFreeRepresentableFunctor X X.ringCatSheaf).obj U) M i ≃ₗ[K]
      Sheaf.H'.{u} (nativeModuleAbelianSheaf X M) i U :=
  letI := nativeRepresentedCohomologyScalarModule X k M U i
  letI := sheafCohomologyCoefficientModule (nativeModuleAbelianSheaf X M)
    (nativeModuleScalarAction X k M) i U
  { nativeRepresentableCohomologyAddEquiv X X.ringCatSheaf U M i with
    map_smul' := nativeRepresentableComparison_smul X k M U i }

def nativeRepresentedGlobalCanonicalLinearEquiv (i : ℕ) :
    letI := nativeRepresentedCohomologyScalarModule X k M ⊤ i
    letI := nativeModuleCohomologyModule X k M i
    Ext.{u} ((nativeFreeRepresentableFunctor X X.ringCatSheaf).obj ⊤) M i ≃ₗ[K]
      nativeModuleCohomology X M i := by
  let hT : IsTerminal (⊤ : X.Opens) :=
    IsTerminal.ofUniqueHom (fun U => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  exact (nativeRepresentableCanonicalLinearEquiv X k M ⊤ i).trans
    (sheafCohomologyTerminalLinearEquiv (Opens.grothendieckTopology X) hT
      (nativeModuleAbelianSheaf X M) (nativeModuleScalarAction X k M) i)

end Ladic
