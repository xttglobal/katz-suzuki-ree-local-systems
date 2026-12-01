/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StructuralAdditiveScalarAction
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian

/-! Scalars on a module sheaf and its Ext-defined cohomology come from
multiplication by the original global functions. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u t
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) {K : Type t} [CommRing K]
  (k : K →+* Γ(X, ⊤)) (M : SheafOfModules.{u} X.ringCatSheaf)

abbrev nativeModuleAbelianSheaf := (SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj M

def nativeModuleAdditiveScalarMap (a : K) : End (nativeModuleAbelianSheaf X M) :=
  ⟨{ app U := AddCommGrpCat.ofHom
       { toFun m := structuralConstantSection X k U.unop a • m
         map_zero' := smul_zero _
         map_add' m n := smul_add _ m n }
     naturality := by
       intro U V i
       ext m
       change M.val.obj U at m
       change structuralConstantSection X k V.unop a • M.val.map i m =
         M.val.map i (structuralConstantSection X k U.unop a • m)
       rw [M.val.map_smul]
       exact congrArg (fun c => c • M.val.map i m)
         (structuralConstantSection_res X k i.unop a).symm }⟩

def nativeModuleScalarAction : K →+* End (nativeModuleAbelianSheaf X M) where
  toFun := nativeModuleAdditiveScalarMap X k M
  map_one' := by
    change nativeModuleAdditiveScalarMap X k M 1 = 𝟙 _
    apply CategoryTheory.Sheaf.hom_ext
    ext U m
    change M.val.obj U at m
    change structuralConstantSection X k U.unop 1 • m = m
    rw [map_one, one_smul]
  map_mul' a b := by
    change nativeModuleAdditiveScalarMap X k M (a * b) =
      nativeModuleAdditiveScalarMap X k M b ≫ nativeModuleAdditiveScalarMap X k M a
    apply CategoryTheory.Sheaf.hom_ext
    ext U m
    change M.val.obj U at m
    change structuralConstantSection X k U.unop (a * b) • m =
      structuralConstantSection X k U.unop a • (structuralConstantSection X k U.unop b • m)
    rw [map_mul, mul_smul]
  map_zero' := by
    change nativeModuleAdditiveScalarMap X k M 0 = 0
    apply CategoryTheory.Sheaf.hom_ext
    ext U m
    change M.val.obj U at m
    change structuralConstantSection X k U.unop 0 • m = 0
    rw [map_zero, zero_smul]
  map_add' a b := by
    change nativeModuleAdditiveScalarMap X k M (a + b) =
      nativeModuleAdditiveScalarMap X k M a + nativeModuleAdditiveScalarMap X k M b
    apply CategoryTheory.Sheaf.hom_ext
    ext U m
    change M.val.obj U at m
    change structuralConstantSection X k U.unop (a + b) • m =
      structuralConstantSection X k U.unop a • m + structuralConstantSection X k U.unop b • m
    rw [map_add, add_smul]

theorem nativeModuleScalarAction_apply (a : K) (U : X.Opens) (m : M.val.obj (op U)) :
    (nativeModuleScalarAction X k M a).hom.app (op U) m =
      structuralConstantSection X k U a • m := rfl

theorem nativeModuleScalarAction_naturality {N : SheafOfModules.{u} X.ringCatSheaf}
    (f : M ⟶ N) (a : K) :
    nativeModuleScalarAction X k M a ≫ (SheafOfModules.toSheaf X.ringCatSheaf).map f =
      (SheafOfModules.toSheaf X.ringCatSheaf).map f ≫ nativeModuleScalarAction X k N a := by
  ext U m
  exact (f.val.app U).hom.map_smul _ m

theorem structuralConstantSection_top (a : K) :
    structuralConstantSection X k ⊤ a = k a := by
  change X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op (k a) = k a
  rw [show (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤) = 𝟙 _ from Subsingleton.elim _ _,
    op_id, X.presheaf.map_id]
  rfl

abbrev nativeModuleCohomology (i : ℕ) :=
  Sheaf.H.{u,u} (nativeModuleAbelianSheaf X M) i

abbrev nativeModuleCohomologyModule (i : ℕ) : Module K (nativeModuleCohomology X M i) :=
  additiveFunctorScalarModule
    (Sheaf.functorH.{u,u} (Opens.grothendieckTopology X) i)
    (nativeModuleAbelianSheaf X M) (nativeModuleScalarAction X k M)

def nativeModuleCohomologyZeroLinearEquiv :
    letI := nativeModuleCohomologyModule X k M 0
    letI := Module.compHom (M.val.obj (op (⊤ : X.Opens))) k
    nativeModuleCohomology X M 0 ≃ₗ[K] M.val.obj (op (⊤ : X.Opens)) :=
  by
    letI := nativeModuleCohomologyModule X k M 0
    letI := Module.compHom (M.val.obj (op (⊤ : X.Opens))) k
    let hT : CategoryTheory.Limits.IsTerminal (⊤ : X.Opens) :=
      CategoryTheory.Limits.IsTerminal.ofUniqueHom
        (fun U => homOfLE (le_top : U ≤ (⊤ : X.Opens)))
          (fun _ _ => Subsingleton.elim _ _)
    let e : nativeModuleCohomology X M 0 ≃+ M.val.obj (op (⊤ : X.Opens)) :=
      Sheaf.H.equiv₀ (nativeModuleAbelianSheaf X M) hT
    refine { e with map_smul' := ?_ }
    intro a x
    change e (Sheaf.H.map (nativeModuleScalarAction X k M a) 0 x) = k a • e x
    calc
      _ = (nativeModuleScalarAction X k M a).hom.app (op (⊤ : X.Opens)) (e x) :=
        (Sheaf.H.equiv₀_naturality hT (nativeModuleScalarAction X k M a) x).symm
      _ = k a • e x := by
        rw [nativeModuleScalarAction_apply, structuralConstantSection_top]

end Ladic
