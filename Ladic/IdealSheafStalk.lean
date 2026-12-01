/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Ideals in scheme stalks induced by ideal-sheaf data. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {X U : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def idealSheafStalk (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (V : X.affineOpens) (hx : x ∈ V.1), (I.ideal V).map (X.presheaf.germ V.1 x hx).hom

theorem idealSheafStalk_map_germ_of_le (I : X.IdealSheafData) (V W : X.affineOpens)
    (h : W ≤ V) (x : X) (hx : x ∈ W.1) :
    (I.ideal V).map (X.presheaf.germ V.1 x (h hx)).hom =
      (I.ideal W).map (X.presheaf.germ W.1 x hx).hom := by
  rw [← I.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp, X.presheaf.germ_res']

theorem idealSheafStalk_eq_map_germ (I : X.IdealSheafData) (V : X.affineOpens)
    (x : X) (hx : x ∈ V.1) :
    idealSheafStalk I x = (I.ideal V).map (X.presheaf.germ V.1 x hx).hom := by
  apply le_antisymm
  · refine iSup_le fun W => iSup_le fun hxW => ?_
    obtain ⟨_, ⟨Z, hZ, rfl⟩, hxZ, hZVW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ V.1 ⊓ W.1 from ⟨hx, hxW⟩) (V.1 ⊓ W.1).2
    have hZV : (⟨Z, hZ⟩ : X.affineOpens) ≤ V := fun _ hz => (hZVW hz).1
    have hZW : (⟨Z, hZ⟩ : X.affineOpens) ≤ W := fun _ hz => (hZVW hz).2
    rw [idealSheafStalk_map_germ_of_le I W ⟨Z, hZ⟩ hZW x hxZ,
      idealSheafStalk_map_germ_of_le I V ⟨Z, hZ⟩ hZV x hxZ]
  · exact le_iSup_of_le V (le_iSup_of_le hx le_rfl)

theorem idealSheafData_eq_of_stalks (I J : X.IdealSheafData)
    (h : ∀ x, idealSheafStalk I x = idealSheafStalk J x) : I = J := by
  apply Scheme.IdealSheafData.ext
  funext V
  apply V.2.ideal_ext_iff.mpr
  intro x hx
  rw [← idealSheafStalk_eq_map_germ I V x hx, ← idealSheafStalk_eq_map_germ J V x hx]
  exact h x

end Ladic
