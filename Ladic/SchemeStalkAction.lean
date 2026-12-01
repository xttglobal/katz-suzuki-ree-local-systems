/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeFixedStalk
public import Mathlib.Algebra.Ring.Aut

/-! The action on the local ring at a fixed scheme point. Inversion
compensates for contravariance of scheme pullback. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u v

theorem stalkMapAt_congr {X Y : Scheme.{u}} (f g : X ⟶ Y) (hfg : f = g)
    (x : X) (y : Y) (hf : f x = y) (hg : g x = y) :
    stalkMapAt f x y hf = stalkMapAt g x y hg := by
  subst g
  rfl

theorem stalkMapAt_id (X : Scheme.{u}) (x : X) (h : (𝟙 X : X ⟶ X) x = x) :
    stalkMapAt (𝟙 X) x x h = 𝟙 (X.presheaf.stalk x) := by
  change (𝟙 X : X ⟶ X).stalkMap x = _
  exact Scheme.Hom.stalkMap_id X x

instance stalkMapAt_iso {X Y : Scheme.{u}} (e : X ≅ Y) (x : X) (y : Y) (h : e.hom x = y) :
    IsIso (stalkMapAt e.hom x y h) := by
  unfold stalkMapAt
  infer_instance

def schemeStalkAction {G : Type v} [Group G] {X : Scheme.{u}}
    (A : G →* Aut X) (x : X) (hfix : ∀ g : G, (A g).hom x = x) :
    G →* RingAut (X.presheaf.stalk x) where
  toFun g := (asIso (stalkMapAt (A g⁻¹).hom x x (hfix g⁻¹))).commRingCatIsoToRingEquiv
  map_one' := by
    apply RingEquiv.ext
    intro a
    change stalkMapAt (A (1 : G)⁻¹).hom x x (hfix (1 : G)⁻¹) a = a
    have he : (A (1 : G)⁻¹).hom = 𝟙 X := by rw [inv_one, map_one]; rfl
    rw [stalkMapAt_congr _ _ he x x (hfix (1 : G)⁻¹) rfl, stalkMapAt_id]
    rfl
  map_mul' g h := by
    apply RingEquiv.ext
    intro a
    have he : (A (g * h)⁻¹).hom = (A g⁻¹).hom ≫ (A h⁻¹).hom := by
      rw [mul_inv_rev, map_mul]
      rfl
    have hs := (stalkMapAt_congr _ _ he x x (hfix _) ((congrArg (A h⁻¹).hom (hfix g⁻¹)).trans
      (hfix h⁻¹))).trans (stalkMapAt_comp (A g⁻¹).hom (A h⁻¹).hom x x x (hfix _) (hfix _))
    exact congrArg (fun k : X.presheaf.stalk x ⟶ X.presheaf.stalk x => k a) hs

theorem schemeStalkAction_apply {G : Type v} [Group G] {X : Scheme.{u}}
    (A : G →* Aut X) (x : X) (hfix : ∀ g : G, (A g).hom x = x)
    (g : G) (a : X.presheaf.stalk x) :
    schemeStalkAction A x hfix g a = stalkMapAt (A g⁻¹).hom x x (hfix g⁻¹) a := rfl

end Ladic
