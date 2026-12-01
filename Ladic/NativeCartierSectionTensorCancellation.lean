/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdealModuleTensorLocalFactorization
public import Ladic.NativeModuleOverMonomorphism
public import Ladic.NativeCartierTensorCancellation

/-! Local coefficient identities for the same monic section construct the
global tensor trivialization and the inverse Cartier line. -/
@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeCartierSectionTensorIso_exists {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (M : NativeGeometricLine X)
    (σ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M.val) [Mono σ]
    {I : Type v} (U : I → X.Opens) (cover : ∀ x : X, ∃ a, x ∈ U a)
    (eI : ∀ a, (idealSheafModule D.idealSheaf).over (U a) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (U a)))
    (eM : ∀ a, M.val.over (U a) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U a)))
    (fac : ∀ a, σ.over (U a) ≫ (eM a).hom =
      (eI a).inv ≫ (idealSheafModuleι D.idealSheaf).over (U a)) :
    ∃ ν : moduleTensor (R := X.sheaf.obj) (idealSheafModule D.idealSheaf) M.val ≅
      SheafOfModules.unit X.ringCatSheaf,
      ν.hom ≫ σ = idealModuleTensorAction D.idealSheaf M.val := by
  exact nativeOverCoverSectionFactorization_of_mono U cover σ
    (idealModuleTensorAction D.idealSheaf M.val)
    (fun a => moduleTensorLocalTrivialization (R := X.sheaf.obj) (U a) (eI a) (eM a))
    (fun a => idealModuleTensorLocalFactorization D.idealSheaf M.val (U a)
      σ (eI a) (eM a) (fac a))

def nativeCartierSectionInverseLineIso {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (M : NativeGeometricLine X)
    (σ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M.val) [Mono σ]
    {I : Type v} (U : I → X.Opens) (cover : ∀ x : X, ∃ a, x ∈ U a)
    (eI : ∀ a, (idealSheafModule D.idealSheaf).over (U a) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (U a)))
    (eM : ∀ a, M.val.over (U a) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U a)))
    (fac : ∀ a, σ.over (U a) ≫ (eM a).hom =
      (eI a).inv ≫ (idealSheafModuleι D.idealSheaf).over (U a)) :
    M.val ≅ (effectiveCartierInverseLine D).val :=
  nativeCartierTensorCancellationIso D M
    ⟨(nativeCartierSectionTensorIso_exists D M σ U cover eI eM fac).choose⟩

end Ladic
