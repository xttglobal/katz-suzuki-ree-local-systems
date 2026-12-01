/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

open Polynomial

namespace Ladic

/-- In any field containing a finite field, the roots of X^q-X are exactly
the image of that finite field. This discharges the constant-root condition
without assuming the ambient field itself is finite. -/
theorem finiteField_root_in_range {k K : Type*} [Field k] [Fintype k] [Field K]
    (f : k →+* K) {a : K} (ha : a ^ Fintype.card k = a) : ∃ b : k, f b = a := by
  let P : k[X] := X ^ Fintype.card k - X
  have hs : P.Splits := by
    rw [splits_iff_card_roots]
    simp only [P, FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def,
      Finset.card_univ, FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]
  have hp : P.map f ≠ 0 := by
    simpa only [P, Polynomial.map_sub, Polynomial.map_pow, map_X] using
      (FiniteField.X_pow_card_sub_X_ne_zero K (p := Fintype.card k) Fintype.one_lt_card)
  have hr : a ∈ (P.map f).roots := (mem_roots hp).mpr (by
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot.def,
      eval_sub, eval_pow, eval_X, ha, sub_self])
  rw [hs.roots_map f] at hr
  obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp hr
  exact ⟨b, hb⟩

end Ladic
