/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Topology.Sheaves.Stalks

/-! Stalks of the underlying abelian sheaves detect equality,
monomorphisms and isomorphisms of scheme module morphisms. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {T : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} T}
  {M N : SheafOfModules.{u} R}

theorem nativeModuleHom_eq_of_stalks (f g : M ⟶ N)
    (h : ∀ x : T,
      (TopCat.Presheaf.stalkFunctor Ab x).map
        ((SheafOfModules.toSheaf R).map f).hom =
      (TopCat.Presheaf.stalkFunctor Ab x).map
        ((SheafOfModules.toSheaf R).map g).hom) : f = g := by
  apply (SheafOfModules.toSheaf R).map_injective
  apply CategoryTheory.Sheaf.hom_ext
  ext U m
  apply TopCat.Presheaf.section_ext
    ((SheafOfModules.toSheaf R).obj N) U.unop
  intro x hx
  change TopCat.Presheaf.germ ((SheafOfModules.toSheaf R).obj N).obj U.unop x hx
      (((SheafOfModules.toSheaf R).map f).hom.app U m) =
    TopCat.Presheaf.germ ((SheafOfModules.toSheaf R).obj N).obj U.unop x hx
      (((SheafOfModules.toSheaf R).map g).hom.app U m)
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply,
    ← TopCat.Presheaf.stalkFunctor_map_germ_apply, h x]

theorem nativeModuleHom_mono_of_stalks (f : M ⟶ N)
    (h : ∀ x : T, Mono ((TopCat.Presheaf.stalkFunctor Ab x).map
      ((SheafOfModules.toSheaf R).map f).hom)) : Mono f := by
  letI := h
  letI : Mono ((SheafOfModules.toSheaf R).map f) :=
    TopCat.Presheaf.mono_of_stalk_mono _
  exact (SheafOfModules.toSheaf R).mono_of_mono_map inferInstance

theorem nativeModuleHom_isIso_of_stalks (f : M ⟶ N)
    (h : ∀ x : T, IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map
      ((SheafOfModules.toSheaf R).map f).hom)) : IsIso f := by
  letI := h
  letI : IsIso ((SheafOfModules.toSheaf R).map f) :=
    TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _
  exact isIso_of_reflects_iso f (SheafOfModules.toSheaf R)

end Ladic
