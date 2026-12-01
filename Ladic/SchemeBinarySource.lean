/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeBinaryDescent

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry

theorem compactSpace_of_binaryCover {X Y Z : Scheme}
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]
    [CompactSpace X] [CompactSpace Y]
    (H : ∀ z : Z, (∃ x, i x = z) ∨ (∃ y, j y = z)) : CompactSpace Z := by
  let C := binaryOpenCover i j H
  letI : Finite C.I₀ := inferInstanceAs (Finite Bool)
  have : ∀ t, CompactSpace (C.X t) := by
    intro t
    cases t <;> assumption
  exact C.compactSpace

theorem property_of_binary_source (P : MorphismProperty Scheme)
    [IsZariskiLocalAtSource P] {X Y Z T : Scheme}
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]
    (H : ∀ z : Z, (∃ x, i x = z) ∨ (∃ y, j y = z)) (f : Z ⟶ T)
    (hi : P (i ≫ f)) (hj : P (j ≫ f)) : P f := by
  apply IsZariskiLocalAtSource.of_openCover (binaryOpenCover i j H)
  intro t
  cases t
  · exact hi
  · exact hj

end Ladic
