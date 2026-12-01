/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeModuleStalkDetection

/-! Equality and invertibility of module morphisms are detected on a
covering family of open immersions. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {M N : X.Modules}

theorem nativeModuleHom_eq_of_openCover {I : Type v}
    (Y : I → Scheme.{u}) (i : ∀ a, Y a ⟶ X) [∀ a, IsOpenImmersion (i a)]
    (cover : ∀ x : X, ∃ a, ∃ y : Y a, i a y = x)
    (f g : M ⟶ N)
    (h : ∀ a, (Scheme.Modules.restrictFunctor (i a)).map f =
      (Scheme.Modules.restrictFunctor (i a)).map g) : f = g := by
  apply nativeModuleHom_eq_of_stalks
  intro x
  obtain ⟨a, y, rfl⟩ := cover x
  let e := Scheme.Modules.restrictStalkNatIso (i a) y
  have hf := e.hom.naturality f
  have hg := e.hom.naturality g
  have hl := congrArg
    ((Scheme.Modules.toPresheaf (Y a) ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map) (h a)
  apply (cancel_epi (e.hom.app M)).mp
  exact hf.symm.trans ((congrArg (fun z => z ≫ e.hom.app N) hl).trans hg)

theorem nativeModuleHom_isIso_of_openCover {I : Type v}
    (Y : I → Scheme.{u}) (i : ∀ a, Y a ⟶ X) [∀ a, IsOpenImmersion (i a)]
    (cover : ∀ x : X, ∃ a, ∃ y : Y a, i a y = x)
    (f : M ⟶ N)
    (h : ∀ a, IsIso ((Scheme.Modules.restrictFunctor (i a)).map f)) : IsIso f := by
  apply nativeModuleHom_isIso_of_stalks
  intro x
  obtain ⟨a, y, rfl⟩ := cover x
  letI := h a
  let e := Scheme.Modules.restrictStalkNatIso (i a) y
  letI : IsIso ((Scheme.Modules.toPresheaf (Y a) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
      ((Scheme.Modules.restrictFunctor (i a)).map f)) := Functor.map_isIso _ _
  letI : IsIso ((Scheme.Modules.restrictFunctor (i a) ⋙
      Scheme.Modules.toPresheaf (Y a) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map f) := by
    change IsIso ((Scheme.Modules.toPresheaf (Y a) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
      ((Scheme.Modules.restrictFunctor (i a)).map f))
    infer_instance
  letI : IsIso (e.hom.app N) := (e.app N).isIso_hom
  exact IsIso.of_isIso_fac_left (e.hom.naturality f).symm

end Ladic
