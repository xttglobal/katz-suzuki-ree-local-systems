/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.FunctionField

/-! A unit of a scheme stalk is represented by a unit on an open
neighborhood of that point. This allows a rational line frame to be
normalized on an infinity neighborhood, rather than assuming that its
stalk unit already has a global representative. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry

theorem nativeStalkUnit_neighborhood {X : Scheme} {x : X}
    (t : X.presheaf.stalk x) (ht : IsUnit t) :
    ∃ (V : X.Opens) (hx : x ∈ V) (s : Γ(X, V)),
      IsUnit s ∧ X.presheaf.germ V x hx s = t := by
  obtain ⟨U, hxU, a, ha⟩ := X.presheaf.exists_germ_eq t
  have hxV : x ∈ X.basicOpen a := by
    rw [Scheme.mem_basicOpen X a x hxU, ha]
    exact ht
  refine ⟨X.basicOpen a, hxV,
    X.presheaf.map (X.basicOpen_le a).hom.op a,
    X.toRingedSpace.isUnit_res_basicOpen a, ?_⟩
  exact (X.presheaf.germ_res_apply (X.basicOpen_le a).hom x hxV a).trans ha

end Ladic
