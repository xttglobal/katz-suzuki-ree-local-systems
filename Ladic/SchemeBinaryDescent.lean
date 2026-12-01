/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Morphisms.Basic

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

def binaryOpenCover {A B Z : Scheme} (i : A ⟶ Z) (j : B ⟶ Z)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (H : ∀ z : Z, (∃ a, i a = z) ∨ (∃ b, j b = z)) : Z.OpenCover where
  I₀ := Bool
  X | false => A | true => B
  f | false => i | true => j
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro z
      rcases H z with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact ⟨false, a, ha⟩
      · exact ⟨true, b, hb⟩
    · intro b
      cases b <;> infer_instance

theorem property_of_binary_pullbacks (P : MorphismProperty Scheme)
    [IsZariskiLocalAtTarget P] {X Y Z A B : Scheme}
    (i : A ⟶ B) (j : Z ⟶ B) [IsOpenImmersion i] [IsOpenImmersion j]
    (cover : ∀ z : B, (∃ a, i a = z) ∨ (∃ b, j b = z))
    {W : Scheme} (k : W ⟶ B) (l : X ⟶ W) (r : Y ⟶ W)
    (a : X ⟶ A) (b : Y ⟶ Z)
    (hl : IsPullback l a k i) (hr : IsPullback r b k j)
    (ha : P a) (hb : P b) : P k := by
  apply IsZariskiLocalAtTarget.of_openCover (binaryOpenCover i j cover)
  intro t
  cases t
  · change P (pullback.snd k i)
    rw [← hl.isoPullback_inv_snd, P.cancel_left_of_respectsIso]
    exact ha
  · change P (pullback.snd k j)
    rw [← hr.isoPullback_inv_snd, P.cancel_left_of_respectsIso]
    exact hb

end Ladic
