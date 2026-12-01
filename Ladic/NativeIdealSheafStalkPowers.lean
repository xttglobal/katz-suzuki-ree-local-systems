/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.IdealSheafStalk

/-! Powers of the quasi-coherent ideal sheaf commute with its stalk
ideal. This preserves the full ideal, including its nilpotent powers,
rather than replacing it by the support. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem idealSheafStalk_pow {X : Scheme} (I : X.IdealSheafData) (x : X) (k : ℕ) :
    idealSheafStalk (I ^ k) x = idealSheafStalk I x ^ k := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  rw [idealSheafStalk_eq_map_germ (I ^ k) ⟨U, hU⟩ x hx,
    idealSheafStalk_eq_map_germ I ⟨U, hU⟩ x hx]
  change Ideal.map (X.presheaf.germ U x hx).hom (I.ideal ⟨U, hU⟩ ^ k) = _
  exact Ideal.map_pow _ _ _

end Ladic
