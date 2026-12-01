/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeBinaryIntersection

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem binaryGluing_isPullback {U X Y : Scheme} (f : U ⟶ X) (g : U ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    IsPullback f g (pushout.inl f g) (pushout.inr f g) := by
  letI := (binaryGluing_open f g).1
  refine IsOpenImmersion.isPullback f g (pushout.inl f g) (pushout.inr f g)
    pushout.condition.symm ?_
  ext y
  change (∃ x, pushout.inl f g x = pushout.inr f g y) ↔ ∃ u, g u = y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, _, hu⟩ := (binaryGluing_eq_iff f g x y).mp hx
    exact ⟨u, hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨f u, (binaryGluing_eq_iff f g (f u) (g u)).mpr ⟨u, rfl, rfl⟩⟩

end Ladic
