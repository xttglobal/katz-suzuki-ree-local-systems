/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! On an affine scheme, a morphism from a module presheaf into a module
sheaf can be recovered from the coefficient-ring linear map. The source
need not be a sheaf. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Functor AlgebraicGeometry TopologicalSpace Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R : CommRingCat.{u}}

def affineModulePresheafCoefficients (P : (Spec R).PresheafOfModules) :
    TopCat.Presheaf (ModuleCat R) (Spec R) :=
  ((PresheafOfModules.forgetToPresheafModuleCat (.op ⊤)
    (CategoryTheory.Limits.initialOpOfTerminal CategoryTheory.Limits.isTerminalTop)).obj P) ⋙
      ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom

def affineModulePresheafCoefficientsMap {P Q : (Spec R).PresheafOfModules} (f : P ⟶ Q) :
    affineModulePresheafCoefficients P ⟶ affineModulePresheafCoefficients Q :=
  whiskerRight ((PresheafOfModules.forgetToPresheafModuleCat (.op ⊤)
    (CategoryTheory.Limits.initialOpOfTerminal CategoryTheory.Limits.isTerminalTop)).map f)
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom)

def affineModulePresheafHom (P : (Spec R).PresheafOfModules) (N : (Spec R).Modules)
    (f : affineModulePresheafCoefficients P ⟶ (modulesSpecToSheaf.obj N).obj) :
    P ⟶ N.val where
  app U := ModuleCat.ofHom
    (X := P.obj U) (Y := N.val.obj U)
    ⟨(f.app U).hom.toAddHom, by
      intro t m
      apply TopCat.Presheaf.IsSheaf.section_ext (modulesSpecToSheaf.obj N).2
      intro x hxU
      obtain ⟨a, ⟨_, ⟨r, rfl⟩, rfl⟩, hxr, hrU : PrimeSpectrum.basicOpen _ ≤ _⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxU U.unop.2
      refine ⟨_, hrU, hxr, ?_⟩
      refine Eq.trans ?_ (N.val.map_smul (homOfLE hrU).op t _).symm
      change N.val.map (homOfLE hrU).op (f.app _ _) =
        _ • N.val.map (homOfLE hrU).op (f.app _ _)
      have (y : _) : f.app _ (P.map (homOfLE hrU).op y) =
          N.val.map (homOfLE hrU).op (f.app _ y) :=
        congr($(f.naturality (homOfLE hrU).op).hom y)
      rw [← this, ← this, P.map_smul]
      generalize (Spec R).presheaf.map (homOfLE hrU).op t = t
      letI := Module.compHom (R := Γ(Spec R, PrimeSpectrum.basicOpen r))
        (P.obj (.op (PrimeSpectrum.basicOpen r)))
        (algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen r))
      haveI : IsScalarTower R Γ(Spec R, PrimeSpectrum.basicOpen r)
          (P.obj (.op (PrimeSpectrum.basicOpen r))) :=
        .of_algebraMap_smul fun _ _ => rfl
      letI := Module.compHom Γ(N, PrimeSpectrum.basicOpen r)
        (algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen r))
      haveI : IsScalarTower R Γ(Spec R, PrimeSpectrum.basicOpen r)
          Γ(N, PrimeSpectrum.basicOpen r) :=
        .of_algebraMap_smul fun _ _ => rfl
      exact (IsLocalization.linearMap_compatibleSMul (.powers (M := R) r)
        Γ(Spec R, PrimeSpectrum.basicOpen r)
        (P.obj (.op (PrimeSpectrum.basicOpen r))) Γ(N, PrimeSpectrum.basicOpen r)).map_smul
          (f.app _).hom _ _⟩
  naturality := by
    intro U V i
    ext x
    exact congr($(f.naturality i).hom x)

def affineModulePresheafHomEquiv (P : (Spec R).PresheafOfModules)
    (N : (Spec R).Modules) :
    (P ⟶ N.val) ≃
      (affineModulePresheafCoefficients P ⟶ (modulesSpecToSheaf.obj N).obj) where
  toFun f := affineModulePresheafCoefficientsMap f
  invFun := affineModulePresheafHom P N
  left_inv f := by ext U x; rfl
  right_inv f := by ext U x; rfl

end Ladic
