/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeOpenCoverHomDetection

/-! The slice restrictions used by the retained line and tensor frames
detect global equality and isomorphisms. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {M N : X.Modules}

theorem nativeModuleHom_eq_of_overCover {I : Type v}
    (U : I → X.Opens) (cover : ∀ x : X, ∃ a, x ∈ U a)
    (f g : M ⟶ N) (h : ∀ a, f.over (U a) = g.over (U a)) : f = g := by
  apply nativeModuleHom_eq_of_openCover (fun a => (U a).toScheme)
    (fun a => (U a).ι) (fun x => by
      obtain ⟨a, hx⟩ := cover x
      exact ⟨a, ⟨x, hx⟩, rfl⟩)
  intro a
  let e := Scheme.Modules.overFunctorEquiv (U a)
  have hf := e.hom.naturality f
  have hg := e.hom.naturality g
  have hl := congrArg (Scheme.Modules.overEquiv (U a)).functor.map (h a)
  apply (cancel_epi (e.hom.app M)).mp
  exact hf.symm.trans ((congrArg (fun z => z ≫ e.hom.app N) hl).trans hg)

theorem nativeModuleHom_isIso_of_overCover {I : Type v}
    (U : I → X.Opens) (cover : ∀ x : X, ∃ a, x ∈ U a)
    (f : M ⟶ N) (h : ∀ a, IsIso (f.over (U a))) : IsIso f := by
  apply nativeModuleHom_isIso_of_openCover (fun a => (U a).toScheme)
    (fun a => (U a).ι) (fun x => by
      obtain ⟨a, hx⟩ := cover x
      exact ⟨a, ⟨x, hx⟩, rfl⟩)
  intro a
  letI := h a
  letI : IsIso ((SheafOfModules.overFunctor X.ringCatSheaf (U a) ⋙
      (Scheme.Modules.overEquiv (U a)).functor).map f) := by
    change IsIso ((Scheme.Modules.overEquiv (U a)).functor.map (f.over (U a)))
    infer_instance
  exact (NatIso.isIso_map_iff (Scheme.Modules.overFunctorEquiv (U a)) f).mp
    inferInstance

end Ladic
