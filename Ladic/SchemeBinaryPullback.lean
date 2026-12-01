/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeBinaryIntersection

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

private theorem point_lift_of_open_pullback {U V Y B : Scheme}
    {g : U ⟶ Y} {h : U ⟶ V} {b : Y ⟶ B} {j : V ⟶ B}
    [IsOpenImmersion j] (H : IsPullback g h b j)
    (y : Y) (v : V) (e : j v = b y) : ∃ u : U, g u = y := by
  obtain ⟨z, hz⟩ := (IsOpenImmersion.range_pullbackFst j b).ge ⟨v, e⟩
  refine ⟨H.isoPullback.inv z, ?_⟩
  simpa only [← Scheme.Hom.comp_apply, H.isoPullback_inv_fst] using hz

variable {U X Y V A B : Scheme}
  (f : U ⟶ X) (g : U ⟶ Y) (i : V ⟶ A) (j : V ⟶ B)
  [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion i] [IsOpenImmersion j]
  (a : X ⟶ A) (b : Y ⟶ B) (h : U ⟶ V)
  (k : pushout f g ⟶ pushout i j)
  (hl : pushout.inl f g ≫ k = a ≫ pushout.inl i j)
  (hr : pushout.inr f g ≫ k = b ≫ pushout.inr i j)

include hl hr

theorem binaryGluing_pullback_left (H : IsPullback g h b j) :
    IsPullback (pushout.inl f g) a k (pushout.inl i j) := by
  letI := (binaryGluing_open f g).1
  letI := (binaryGluing_open i j).1
  apply IsPullback.flip
  refine IsOpenImmersion.isPullback a (pushout.inl f g) (pushout.inl i j) k hl ?_
  ext z
  change (∃ x, pushout.inl i j x = k z) ↔ ∃ x, pushout.inl f g x = z
  constructor
  · rintro ⟨x, hx⟩
    rcases binaryGluing_jointly_surjective f g z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨y, rfl⟩
    · have he : pushout.inl i j x = pushout.inr i j (b y) := by
        exact hx.trans (congrArg (fun (m : Y ⟶ pushout i j) => m y) hr)
      obtain ⟨v, _, hv⟩ := (binaryGluing_eq_iff i j x (b y)).mp he
      obtain ⟨u, hu⟩ := point_lift_of_open_pullback H y v hv
      refine ⟨f u, ?_⟩
      rw [← Scheme.Hom.comp_apply, pushout.condition, Scheme.Hom.comp_apply, hu]
  · rintro ⟨x, rfl⟩
    refine ⟨a x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hl, Scheme.Hom.comp_apply]

theorem binaryGluing_pullback_right (H : IsPullback f h a i) :
    IsPullback (pushout.inr f g) b k (pushout.inr i j) := by
  letI := (binaryGluing_open f g).2
  letI := (binaryGluing_open i j).2
  apply IsPullback.flip
  refine IsOpenImmersion.isPullback b (pushout.inr f g) (pushout.inr i j) k hr ?_
  ext z
  change (∃ y, pushout.inr i j y = k z) ↔ ∃ y, pushout.inr f g y = z
  constructor
  · rintro ⟨y, hy⟩
    rcases binaryGluing_jointly_surjective f g z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have he : pushout.inl i j (a x) = pushout.inr i j y := by
        exact (congrArg (fun (m : X ⟶ pushout i j) => m x) hl).symm.trans hy.symm
      obtain ⟨v, hv, _⟩ := (binaryGluing_eq_iff i j (a x) y).mp he
      obtain ⟨u, hu⟩ := point_lift_of_open_pullback H x v hv
      refine ⟨g u, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← pushout.condition, Scheme.Hom.comp_apply, hu]
    · exact ⟨x, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨b y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hr, Scheme.Hom.comp_apply]

end Ladic
