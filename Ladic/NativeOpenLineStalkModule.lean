/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeOpenLineScalarGerm
public import Mathlib.Algebra.Module.TransferInstance
public import Ladic.NativeStalkScalarActionUniqueness

/-! The local-ring module structure on the additive stalk, transported
through a line trivialization, agrees with the original sheaf's scalar
multiplication on chart-neighborhood germs. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : CommRingCat.{u}} {Y : Scheme.{u}}
  (f : Spec R ⟶ Y) [IsOpenImmersion f]
  (M : Y.Modules) (N : (Spec R).Modules)
  (e : (Scheme.Modules.restrictFunctor f).obj M ≅ N)
  (c : N ≅ SheafOfModules.unit (Spec R).ringCatSheaf)

abbrev nativeOpenLineStalkModule (x : Spec R) :
    Module (Y.presheaf.stalk (f x)) (M.presheaf.stalk (f x)) :=
  (Iso.addCommGroupIsoToAddEquiv (nativeOpenLineStalkCoordinate f M N e c x)).module _

def nativeOpenLineStalkLinearCoordinate (x : Spec R) :
    letI := nativeOpenLineStalkModule f M N e c x
    M.presheaf.stalk (f x) ≃ₗ[Y.presheaf.stalk (f x)] Y.presheaf.stalk (f x) :=
  (Iso.addCommGroupIsoToAddEquiv (nativeOpenLineStalkCoordinate f M N e c x)).linearEquiv _

theorem nativeOpenLineStalkModule_smul_germ (x : Spec R) (U : (Spec R).Opens)
    (hx : x ∈ U) (r : Γ(Y, f ''ᵁ U)) (ω : Γ(M, f ''ᵁ U)) :
    letI := nativeOpenLineStalkModule f M N e c x
    Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) r •
      M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω =
        M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) (r • ω) := by
  letI := nativeOpenLineStalkModule f M N e c x
  apply (nativeOpenLineStalkLinearCoordinate f M N e c x).injective
  rw [LinearEquiv.map_smul]
  exact (nativeOpenLineStalkCoordinate_smul_germ f M N e c x U hx r ω).symm

theorem nativeOpenLineStalkModule_nativeScalarCompatibility (x : Spec R) :
    letI := nativeOpenLineStalkModule f M N e c x
    (fun (r : Y.presheaf.stalk (f x)) (ω : M.presheaf.stalk (f x)) => r • ω) =
      nativeSchemeStalkSMul M (f x) := by
  letI := nativeOpenLineStalkModule f M N e c x
  apply nativeOpenStalkScalarActions_eq_of_germs f M x
  intro U hx r ω
  exact (nativeOpenLineStalkModule_smul_germ f M N e c x U hx r ω).trans
    (nativeSchemeStalkSMul_germ M (f x) (f ''ᵁ U) (by simpa) r ω).symm

end Ladic
