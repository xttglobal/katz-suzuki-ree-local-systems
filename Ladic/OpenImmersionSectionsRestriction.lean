/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Restriction of structural sections under the global section
isomorphisms of open immersions. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem openImmersionGammaIsoTop_inv {A X : Scheme.{u}} (f : A ⟶ X)
    [IsOpenImmersion f] :
    (IsOpenImmersion.ΓIsoTop f).inv =
      f.appLE f.opensRange ⊤ (by
        intro x _
        exact ⟨x, rfl⟩) := by
  simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, eqToHom_op,
    Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]

theorem openImmersionGammaIsoTop_restrict
    {B A X : Scheme.{u}} (f : A ⟶ X) (g : B ⟶ A) (h : B ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (w : g ≫ f = h) (i : h.opensRange ⟶ f.opensRange) :
    X.presheaf.map i.op ≫ (IsOpenImmersion.ΓIsoTop h).inv =
      (IsOpenImmersion.ΓIsoTop f).inv ≫ g.appTop := by
  subst h
  rw [openImmersionGammaIsoTop_inv, openImmersionGammaIsoTop_inv,
    Scheme.Hom.map_appLE, Scheme.Hom.appTop, g.app_eq_appLE,
    Scheme.Hom.appLE_comp_appLE]
  simp only [Scheme.Hom.preimage_top]

theorem openImmersionGammaIsoTop_global {A X : Scheme.{u}} (f : A ⟶ X)
    [IsOpenImmersion f] :
    X.presheaf.map (homOfLE (le_top : f.opensRange ≤ ⊤)).op ≫
      (IsOpenImmersion.ΓIsoTop f).inv = f.appTop := by
  rw [openImmersionGammaIsoTop_inv, Scheme.Hom.map_appLE, Scheme.Hom.appTop,
    f.app_eq_appLE]
  simp only [Scheme.Hom.preimage_top]

end Ladic
