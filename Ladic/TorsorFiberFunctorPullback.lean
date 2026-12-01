/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorFiberMonodromyBasepoint
public import Mathlib.CategoryTheory.Whiskering

/-! A change-of-base functor pulls back a torsor's deck action, chosen
fiber point, regular fiber, and evaluation quotient. The quotient
identity is proved from naturality of the fiber isomorphism. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u v w u' v'
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (H : C ⥤ D) (F : D ⥤ Type w) (F' : C ⥤ Type w)
  {G : Type w} [Group G] (Y : C) (ρ : G →* Aut Y)
  (p' : F'.obj Y) (h' : Function.Bijective (fun g : G => F'.map (ρ g).hom p'))
  (E : H ⋙ F ≅ F')

def torsorFunctorPullbackPoint : F.obj (H.obj Y) := E.inv.app Y p'

theorem torsorFunctorPullbackPoint_orbit (g : G) :
    E.hom.app Y
      (F.map (((Functor.mapAut Y H).comp ρ g).hom)
        (torsorFunctorPullbackPoint H F F' Y p' E)) = F'.map (ρ g).hom p' := by
  change E.hom.app Y
    ((H ⋙ F).map (ρ g).hom (E.inv.app Y p')) = _
  have hn := ConcreteCategory.congr_hom (E.hom.naturality (ρ g).hom) (E.inv.app Y p')
  change E.hom.app Y ((H ⋙ F).map (ρ g).hom (E.inv.app Y p')) =
    F'.map (ρ g).hom (E.hom.app Y (E.inv.app Y p')) at hn
  exact hn.trans (congrArg (fun x => F'.map (ρ g).hom x)
    (E.inv_hom_id_app_apply Y p'))

include h'

theorem torsorFunctorPullbackFiber_regular :
    Function.Bijective (fun g : G => F.map (((Functor.mapAut Y H).comp ρ g).hom)
      (torsorFunctorPullbackPoint H F F' Y p' E)) := by
  constructor
  · intro g k hgk
    apply h'.1
    exact (torsorFunctorPullbackPoint_orbit H F F' Y ρ p' E g).symm.trans
      ((congrArg (E.hom.app Y) hgk).trans
        (torsorFunctorPullbackPoint_orbit H F F' Y ρ p' E k))
  · intro r
    obtain ⟨g, hg⟩ := h'.2 (E.hom.app Y r)
    refine ⟨g, ?_⟩
    apply (E.app Y).toEquiv.injective
    change E.hom.app Y
      (F.map (((Functor.mapAut Y H).comp ρ g).hom)
        (torsorFunctorPullbackPoint H F F' Y p' E)) = E.hom.app Y r
    rw [torsorFunctorPullbackPoint_orbit]
    exact hg

theorem torsorFunctorPullbackMonodromy (α : Aut F) :
    torsorFiberMonodromy F (H.obj Y) ((Functor.mapAut Y H).comp ρ)
      (torsorFunctorPullbackPoint H F F' Y p' E)
      (torsorFunctorPullbackFiber_regular H F F' Y ρ p' h' E) α =
    torsorFiberMonodromy F' Y ρ p' h'
      (Aut.autMulEquivOfIso E
        (Functor.mapAut F ((Functor.whiskeringLeft C D (Type w)).obj H) α)) := by
  let p := torsorFunctorPullbackPoint H F F' Y p' E
  have hp : E.hom.app Y p = p' := E.inv_hom_id_app_apply Y p'
  have h : Function.Bijective (fun g : G => (H ⋙ F).map (ρ g).hom p) :=
    torsorFunctorPullbackFiber_regular H F F' Y ρ p' h' E
  let β := Functor.mapAut F ((Functor.whiskeringLeft C D (Type w)).obj H) α
  have he := torsorFiberMonodromy_iso Y ρ p p' h h' E hp (Aut.autMulEquivOfIso E β)
  rw [MulEquiv.symm_apply_apply] at he
  exact he

end Ladic
