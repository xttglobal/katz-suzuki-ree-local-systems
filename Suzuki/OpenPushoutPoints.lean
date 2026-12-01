/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Limits

/-! Pointwise descriptions of scheme pushouts along two open immersions:
the two charts cover, and equality across charts means equality on the
specified overlap.
-/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {U X Y : Scheme.{u}} (f : U ⟶ X) (g : U ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

theorem openPushout_point_cases (p : ↑(pushout (C := Scheme) f g)) :
    (∃ x : X, pushout.inl f g x = p) ∨ ∃ y : Y, pushout.inr f g y = p := by
  obtain ⟨i, x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) p
  cases i with
  | none =>
      change U at x
      left
      refine ⟨f x, ?_⟩
      change (f ≫ pushout.inl f g) x = p
      exact (congrArg (fun k : U ⟶ pushout f g => k x)
        (colimit.w (span f g) WalkingSpan.Hom.fst)).trans hx
  | some i =>
      cases i with
      | left => exact Or.inl ⟨x, hx⟩
      | right => exact Or.inr ⟨x, hx⟩

theorem openPushout_inl_eq_inr_iff (x : X) (y : Y) :
    pushout.inl f g x = pushout.inr f g y ↔ ∃ z : U, f z = x ∧ g z = y := by
  change colimit.ι (span f g) WalkingSpan.left x = colimit.ι (span f g) WalkingSpan.right y ↔ _
  rw [Scheme.IsLocallyDirected.ι_eq_ι_iff]
  constructor
  · rintro ⟨k, fi, fj, z, hx, hy⟩
    cases k with
    | none =>
        have hi : fi = WalkingSpan.Hom.fst := Subsingleton.elim _ _
        have hj : fj = WalkingSpan.Hom.snd := Subsingleton.elim _ _
        subst fi fj
        exact ⟨z, hx, hy⟩
    | some k =>
        cases k with
        | left => cases fj
        | right => cases fi
  · rintro ⟨z, hx, hy⟩
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, z, hx, hy⟩

theorem openPushout_inr_mem_range_inl_iff (y : Y) :
    pushout.inr f g y ∈ Set.range (pushout.inl f g) ↔ y ∈ Set.range g := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, _, hz⟩ := (openPushout_inl_eq_inr_iff f g x y).mp hx
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨f z, (openPushout_inl_eq_inr_iff f g _ _).mpr ⟨z, rfl, rfl⟩⟩

theorem openPushout_inl_denseRange (hg : DenseRange g) : DenseRange (pushout.inl f g) := by
  intro p
  rcases openPushout_point_cases f g p with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact subset_closure ⟨x, rfl⟩
  · have hy : pushout.inr f g y ∈ closure ((pushout.inr f g) '' Set.range g) :=
      image_closure_subset_closure_image (pushout.inr f g).continuous ⟨y, hg y, rfl⟩
    apply closure_mono (t := Set.range (pushout.inl f g)) ?_ hy
    rintro z ⟨w, ⟨t, rfl⟩, rfl⟩
    exact ⟨f t, (openPushout_inl_eq_inr_iff f g _ _).mpr ⟨t, rfl, rfl⟩⟩

end Suzuki
