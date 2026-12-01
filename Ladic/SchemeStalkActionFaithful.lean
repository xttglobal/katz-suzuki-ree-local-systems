/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkAction
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u v

theorem automorphism_eq_id_of_fixedStalk_id {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    (e : Aut X) (x : X) (hx : e.hom x = x)
    (he : (stalkMapAt e.hom x x hx).hom = RingHom.id (X.presheaf.stalk x)) : e.hom = 𝟙 X := by
  have hg := genericPoint_eq_of_isOpenImmersion e.hom
  have hfield : functionFieldMap e.hom hg = RingHom.id X.functionField := by
    apply IsFractionRing.ringHom_ext (A := (X.presheaf.stalk x))
    intro a
    have h := functionFieldMap_fixedStalk e.hom hg x hx
    rw [he] at h
    exact RingHom.congr_fun h a
  apply hom_eq_of_generic_eq
  have h := functionFieldMap_fromSpecStalk e.hom hg
  rw [hfield] at h
  simpa only [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Category.comp_id] using h.symm

theorem schemeStalkAction_injective {G : Type v} [Group G] {X : Scheme.{u}}
    [IsIntegral X] [X.IsSeparated] (A : G →* Aut X) (hA : Function.Injective A)
    (x : X) (hfix : ∀ g : G, (A g).hom x = x) :
    Function.Injective (schemeStalkAction A x hfix) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm ?_ bot_le
  intro g hg
  change g = 1
  have he : (stalkMapAt (A g⁻¹).hom x x (hfix g⁻¹)).hom = RingHom.id (X.presheaf.stalk x) := by
    apply RingHom.ext
    intro a
    exact congrArg (fun σ : RingAut (X.presheaf.stalk x) => σ a) hg
  have hi : A g⁻¹ = 1 := Iso.ext (automorphism_eq_id_of_fixedStalk_id (A g⁻¹) x (hfix g⁻¹) he)
  exact inv_eq_one.mp (hA (hi.trans (map_one A).symm))

end Ladic
