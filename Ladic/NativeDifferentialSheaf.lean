/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StructuralAdditiveScalarAction
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The module sheaf of differentials over a specified global constant
ring map, constructed from the universal differential presheaf. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u}) (K : Type u) [CommRing K] (k : K →+* Γ(X, ⊤))

def schemeConstantPresheafMap :
    (Functor.const X.Opensᵒᵖ).obj (CommRingCat.of K) ⟶ X.presheaf where
  app U := CommRingCat.ofHom (structuralConstantSection X k U.unop)
  naturality := by
    intro U V f
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (structuralConstantSection_res X k f.unop a).symm

def nativeDifferentialPresheaf : X.PresheafOfModules :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
    (schemeConstantPresheafMap X K k)

def nativeDifferentialPresheafDerivation :
    (nativeDifferentialPresheaf X K k).Derivation' (schemeConstantPresheafMap X K k) :=
  PresheafOfModules.DifferentialsConstruction.derivation' (schemeConstantPresheafMap X K k)

def nativeDifferentialPresheafUniversal :
    (nativeDifferentialPresheafDerivation X K k).Universal :=
  PresheafOfModules.DifferentialsConstruction.isUniversal' (schemeConstantPresheafMap X K k)

def nativeDifferentialPresheafHomEquiv (M : X.PresheafOfModules) :
    (nativeDifferentialPresheaf X K k ⟶ M) ≃
      M.Derivation' (schemeConstantPresheafMap X K k) where
  toFun f := (nativeDifferentialPresheafDerivation X K k).postcomp f
  invFun d := (nativeDifferentialPresheafUniversal X K k).desc d
  left_inv _f := (nativeDifferentialPresheafUniversal X K k).postcomp_injective _ _
    ((nativeDifferentialPresheafUniversal X K k).fac _)
  right_inv d := (nativeDifferentialPresheafUniversal X K k).fac d

def nativeDifferentialModuleSheaf : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (nativeDifferentialPresheaf X K k)

def nativeDifferentialSheafHomEquiv (M : X.Modules) :
    (nativeDifferentialModuleSheaf X K k ⟶ M) ≃
      M.val.Derivation' (schemeConstantPresheafMap X K k) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).trans
    (nativeDifferentialPresheafHomEquiv X K k M.val)

def nativeDifferentialSheafDerivation :
    (nativeDifferentialModuleSheaf X K k).val.Derivation' (schemeConstantPresheafMap X K k) :=
  nativeDifferentialSheafHomEquiv X K k (nativeDifferentialModuleSheaf X K k) (𝟙 _)

theorem nativeDifferentialSheaf_existsUnique (M : X.Modules)
    (d : M.val.Derivation' (schemeConstantPresheafMap X K k)) :
    ∃! f : nativeDifferentialModuleSheaf X K k ⟶ M,
      nativeDifferentialSheafHomEquiv X K k M f = d :=
by
  let e := nativeDifferentialSheafHomEquiv X K k M
  refine ⟨e.symm d, e.apply_symm_apply d, ?_⟩
  intro f hf
  exact e.injective (hf.trans (e.apply_symm_apply d).symm)

end Ladic
