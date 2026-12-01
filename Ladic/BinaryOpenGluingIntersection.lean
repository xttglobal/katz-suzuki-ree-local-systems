/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeBinaryGluing

/-! The common chart is the intersection in a binary open scheme gluing. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ladic

/-- In the scheme pushout of two open immersions, the common chart has
exactly the intersection of the images of the two charts. -/
theorem binaryOpenGluing_overlap_range {W A B : Scheme}
    (f : W ⟶ A) (g : W ⟶ B) [IsOpenImmersion f] [IsOpenImmersion g]
    (z : ↥(pushout (C := Scheme) f g)) :
    (∃ w, (f ≫ pushout.inl f g) w = z) ↔
      (∃ a, pushout.inl f g a = z) ∧ (∃ b, pushout.inr f g b = z) := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨f w, rfl⟩, ⟨g w, ?_⟩⟩
    exact (congrArg (fun h : W ⟶ pushout f g => h w)
      (pushout.condition (f := f) (g := g))).symm
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨k, fi, fj, w, hw, hv⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g)).mp (ha.trans hb.symm)
    rcases k with (_ | (_ | _))
    · cases fi
      cases fj
      exact ⟨w, (congrArg (pushout.inl f g) hw).trans ha⟩
    · cases fj
    · cases fi

end Ladic
