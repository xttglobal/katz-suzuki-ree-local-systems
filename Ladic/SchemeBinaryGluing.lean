/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Limits

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {U X Y : Scheme} (f : U ⟶ X) (g : U ⟶ Y)
  [IsOpenImmersion f] [IsOpenImmersion g]

theorem binaryGluing_open :
    IsOpenImmersion (pushout.inl f g) ∧ IsOpenImmersion (pushout.inr f g) :=
  ⟨inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.left)),
    inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.right))⟩

theorem binaryGluing_jointly_surjective (z : (pushout f g).carrier) :
    (∃ x : X, pushout.inl f g x = z) ∨ (∃ y : Y, pushout.inr f g y = z) := by
  obtain ⟨(_ | (_ | _)), x, hx⟩ :=
    Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) z
  · left
    refine ⟨f x, ?_⟩
    have h : f ≫ pushout.inl f g = colimit.ι (span f g) WalkingSpan.zero :=
      colimit.w (span f g) (WidePushoutShape.Hom.init WalkingPair.left)
    rw [← Scheme.Hom.comp_apply, h]
    exact hx
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨x, hx⟩

end Ladic
