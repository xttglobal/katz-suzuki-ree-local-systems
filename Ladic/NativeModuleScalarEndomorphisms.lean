/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeModuleScalarCohomology

/-! Original global-function multiplication as module endomorphisms.
Forgetting recovers the abelian-sheaf action. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u t
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) {K : Type t} [CommRing K]
  (k : K →+* Γ(X, ⊤)) (M : SheafOfModules.{u} X.ringCatSheaf)

def nativeModuleLinearScalarMap (a : K) : End M :=
  ⟨{ app U := ModuleCat.ofHom
       { toFun m := structuralConstantSection X k U.unop a • m
         map_add' m n := smul_add _ m n
         map_smul' r m := by
           change Γ(X, U.unop) at r
           change structuralConstantSection X k U.unop a • (r • m) =
             r • (structuralConstantSection X k U.unop a • m)
           exact smul_comm _ _ _ }
     naturality := by
       intro U V i
       ext m
       change structuralConstantSection X k V.unop a • M.val.map i m =
         M.val.map i (structuralConstantSection X k U.unop a • m)
       rw [M.val.map_smul]
       exact congrArg (fun c => c • M.val.map i m)
         (structuralConstantSection_res X k i.unop a).symm }⟩

theorem nativeModuleLinearScalarMap_forget (a : K) :
    (SheafOfModules.toSheaf X.ringCatSheaf).map (nativeModuleLinearScalarMap X k M a) =
      nativeModuleAdditiveScalarMap X k M a := by
  ext U m
  rfl

def nativeModuleEndScalarAction : K →+* End M where
  toFun := nativeModuleLinearScalarMap X k M
  map_one' := by
    change nativeModuleLinearScalarMap X k M 1 = 𝟙 M
    apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    rw [nativeModuleLinearScalarMap_forget,
      (SheafOfModules.toSheaf X.ringCatSheaf).map_id]
    exact (nativeModuleScalarAction X k M).map_one
  map_mul' a b := by
    apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    change _ = (SheafOfModules.toSheaf X.ringCatSheaf).map
      (nativeModuleLinearScalarMap X k M b ≫ nativeModuleLinearScalarMap X k M a)
    rw [Functor.map_comp, nativeModuleLinearScalarMap_forget,
      nativeModuleLinearScalarMap_forget, nativeModuleLinearScalarMap_forget]
    exact (nativeModuleScalarAction X k M).map_mul a b
  map_zero' := by
    apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    rw [nativeModuleLinearScalarMap_forget, Functor.map_zero]
    exact (nativeModuleScalarAction X k M).map_zero
  map_add' a b := by
    apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    rw [Functor.map_add, nativeModuleLinearScalarMap_forget,
      nativeModuleLinearScalarMap_forget, nativeModuleLinearScalarMap_forget]
    exact (nativeModuleScalarAction X k M).map_add a b

theorem nativeModuleEndScalarAction_forget (a : K) :
    (SheafOfModules.toSheaf X.ringCatSheaf).map (nativeModuleEndScalarAction X k M a) =
      nativeModuleScalarAction X k M a := nativeModuleLinearScalarMap_forget X k M a

theorem nativeModuleEndScalarAction_apply (a : K) (U : X.Opens)
    (m : M.val.obj (op U)) :
    (nativeModuleEndScalarAction X k M a).val.app (op U) m =
      structuralConstantSection X k U a • m := rfl

theorem nativeModuleEndScalarAction_naturality
    {N : SheafOfModules.{u} X.ringCatSheaf} (f : M ⟶ N) (a : K) :
    nativeModuleEndScalarAction X k M a ≫ f =
      f ≫ nativeModuleEndScalarAction X k N a := by
  apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
  rw [Functor.map_comp, Functor.map_comp, nativeModuleEndScalarAction_forget,
    nativeModuleEndScalarAction_forget]
  exact nativeModuleScalarAction_naturality X k M f a

end Ladic
