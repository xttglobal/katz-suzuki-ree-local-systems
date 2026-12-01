/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeModuleAddEquivLinearOfEndomorphisms
import Mathlib.Algebra.Category.Grp.Basic

/-! A scalar-intertwining additive-group isomorphism gives a linear
equivalence. The source and target keep their specified module actions. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u v
variable {R : Type u} [CommRing R] (M : ModuleCat.{v} R)
  (N : Ab.{v}) [Module R N]

def nativeModuleAbScalarIsoLinear
    (e : (forget₂ (ModuleCat.{v} R) Ab.{v}).obj M ≅ N)
    (σ : R → End N) (hσ : ∀ a y, a • y = (σ a).hom y)
    (he : ∀ a, (forget₂ (ModuleCat.{v} R) Ab.{v}).map (a • 𝟙 M) ≫ e.hom =
      e.hom ≫ σ a) : M ≃ₗ[R] N :=
  nativeModuleAddEquivLinearOfEndomorphisms M e.addCommGroupIsoToAddEquiv
    (fun a y => (σ a).hom y) hσ (fun a x => ConcreteCategory.congr_hom (he a) x)

theorem nativeScalarIso_comp {C : Type*} [Category C] {A B D : C}
    (e : A ≅ B) (f : B ≅ D) (a : End A) (b : End B) (d : End D)
    (he : a ≫ e.hom = e.hom ≫ b) (hf : b ≫ f.hom = f.hom ≫ d) :
    a ≫ (e ≪≫ f).hom = (e ≪≫ f).hom ≫ d := by
  change a ≫ (e.hom ≫ f.hom) = (e.hom ≫ f.hom) ≫ d
  calc
    a ≫ (e.hom ≫ f.hom) = (a ≫ e.hom) ≫ f.hom := (Category.assoc _ _ _).symm
    _ = (e.hom ≫ b) ≫ f.hom := congrArg (fun t => t ≫ f.hom) he
    _ = e.hom ≫ (b ≫ f.hom) := Category.assoc _ _ _
    _ = e.hom ≫ (f.hom ≫ d) := congrArg (fun t => e.hom ≫ t) hf
    _ = (e.hom ≫ f.hom) ≫ d := (Category.assoc _ _ _).symm

end Ladic
