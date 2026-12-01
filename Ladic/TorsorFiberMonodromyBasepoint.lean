/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorFiberMonodromy

/-! Naturality of the torsor quotient under a fiber-functor isomorphism
carrying its chosen torsor point. This helper does not postulate that such an
isomorphism exists for any geometric application. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u v w
variable {C : Type u} [Category.{v} C] {F F' : C ⥤ Type w}
  {G : Type w} [Group G] (Y : C) (ρ : G →* Aut Y)
  (p : F.obj Y) (p' : F'.obj Y)
  (h : Function.Bijective (fun g : G => F.map (ρ g).hom p))
  (h' : Function.Bijective (fun g : G => F'.map (ρ g).hom p'))
  (E : F ≅ F') (hp : E.hom.app Y p = p')

include hp

theorem torsorFiberEquiv_iso (g : G) :
    E.hom.app Y (torsorFiberEquiv F Y ρ p h g) = torsorFiberEquiv F' Y ρ p' h' g := by
  change E.hom.app Y (F.map (ρ g).hom p) = F'.map (ρ g).hom p'
  rw [← hp]
  exact ConcreteCategory.congr_hom (E.hom.naturality (ρ g).hom) p

theorem torsorFiberMonodromy_iso (α : Aut F') :
    torsorFiberMonodromy F Y ρ p h ((Aut.autMulEquivOfIso E).symm α) =
      torsorFiberMonodromy F' Y ρ p' h' α := by
  let γ := (Aut.autMulEquivOfIso E).symm α
  let e := torsorFiberEquiv F Y ρ p h
  let e' := torsorFiberEquiv F' Y ρ p' h'
  have ha : E.hom.app Y (γ.hom.app Y p) = α.hom.app Y p' := by
    change E.hom.app Y (E.inv.app Y (α.hom.app Y (E.hom.app Y p))) = α.hom.app Y p'
    rw [E.inv_hom_id_app_apply, hp]
  have hx : α.hom.app Y p' = e' (e.symm (γ.hom.app Y p)) := by
    rw [← torsorFiberEquiv_iso Y ρ p p' h h' E hp, Equiv.apply_symm_apply]
    exact ha.symm
  change (e.symm (γ.hom.app Y p))⁻¹ = (e'.symm (α.hom.app Y p'))⁻¹
  rw [hx, Equiv.symm_apply_apply]

end Ladic
