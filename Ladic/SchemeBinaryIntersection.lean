/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeBinaryGluing

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem binaryGluing_eq_iff {U X Y : Scheme} (f : U ⟶ X) (g : U ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] (x : X) (y : Y) :
    pushout.inl f g x = pushout.inr f g y ↔ ∃ u : U, f u = x ∧ g u = y := by
  constructor
  · intro h
    obtain ⟨(_ | (_ | _)), fi, fj, u, hx, hy⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g)).mp h
    · cases fi
      cases fj
      exact ⟨u, hx, hy⟩
    · cases fj
    · cases fi
  · rintro ⟨u, rfl, rfl⟩
    simp only [← Scheme.Hom.comp_apply, pushout.condition]

end Ladic
